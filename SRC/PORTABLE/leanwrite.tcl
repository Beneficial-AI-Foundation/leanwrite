# LeanWrite for Linux and Windows: the Tcl/Tk desktop adapter.
#
# The macOS app's adapter is AppKit (SRC/NATIVE). On Linux and Windows this file plays
# the same role: it draws the window and menus, turns keystrokes and menu choices into
# requests to the Lean engine (leanwriteCore, one process per window, JSON lines on its
# standard input and output) and renders the snapshot the engine returns. Lean owns
# every document snapshot: text edits, formatting, search, history, structure, review,
# fields, merge, and the RTF and native file formats. Tk owns layout and rendering.
#
# Started by launcher.c, which provides lw_tk_init, lw_json_parse, lw_json_raw,
# lw_json_items and lw_json_quote, and sets ::lw_resources.
#
#   LeanWrite [FILE ...]        open the files (or a new document)
#   LeanWrite --self-test       headless checks of the engine through this adapter
#   LeanWrite --gui-self-test   the same through real windows (needs a display)

namespace eval lw {
    variable version 0.4.1
    variable docs {}
    variable serial 0
    variable untitled 0
    variable windows [expr {$::tcl_platform(platform) eq "windows"}]
    variable gui 0
    variable testing 0
    array set D {}
    # Text widget -> its document window.
    array set Doc {}
}

# ---------------------------------------------------------------------------------
# JSON requests

# lw::obj key {type value} ...   type: s string, n number, b boolean, r raw JSON
proc lw::obj {args} {
    set parts {}
    foreach {key spec} $args {
        lassign $spec type value
        switch -- $type {
            s { set v [lw_json_quote $value] }
            n { if {![string is double -strict $value]} { error "not a number: $value" }; set v $value }
            b { set v [expr {$value ? "true" : "false"}] }
            r { set v $value }
            default { error "unknown JSON type $type" }
        }
        lappend parts "[lw_json_quote $key]:$v"
    }
    return "\{[join $parts ,]\}"
}

proc lw::op {name args} { return [lw::obj op [list s $name] {*}$args] }

# ---------------------------------------------------------------------------------
# The Lean engine

proc lw::corePath {} {
    set dir [file dirname [info nameofexecutable]]
    if {$::lw::windows} { return [file join $dir leanwriteCore.exe] }
    return [file join $dir leanwriteCore]
}

proc lw::engineOpen {} {
    set null [expr {$::lw::windows ? "NUL" : "/dev/null"}]
    set chan [open |[list [lw::corePath] 2> $null] r+]
    fconfigure $chan -encoding utf-8 -translation {auto lf} -buffering full -blocking 1
    return $chan
}

# Send one request; returns {reply-dict raw-line}. Engine refusals become Tcl errors
# with errorcode LEANWRITE, carrying the engine's message.
proc lw::engineCall {chan json} {
    if {[catch {puts $chan $json; flush $chan}]} {
        return -code error -errorcode LEANWRITE "The Lean engine stopped. Your file has not been overwritten."
    }
    if {[gets $chan line] < 0} {
        return -code error -errorcode LEANWRITE "The Lean engine did not return a response."
    }
    set reply [lw_json_parse $line]
    if {![dict get $reply ok]} {
        return -code error -errorcode LEANWRITE [dict get $reply error]
    }
    return [list $reply $line]
}

proc lw::engineClose {chan} { catch {close $chan} }

# ---------------------------------------------------------------------------------
# Documents (window-independent part, also used by the headless self-test)

proc lw::newDoc {w} {
    variable D
    set D($w,chan) [lw::engineOpen]
    set D($w,file) ""
    set D($w,format) native
    set D($w,applying) 0
    set D($w,signature) ""
    set D($w,recovery) ""
    set D($w,images) {}
    set D($w,styles) {}
    set D($w,line) ""
    lw::call $w [lw::op state] 0
}

proc lw::freeDoc {w} {
    variable D
    lw::engineClose $D($w,chan)
    foreach image $D($w,images) { catch {image delete $image} }
    array unset D "$w,*"
}

# Send a request for document $w; stores the new snapshot. Returns the reply dict.
proc lw::call {w json {render 1}} {
    variable D
    lassign [lw::engineCall $D($w,chan) $json] reply line
    set D($w,state) $reply
    set D($w,line) $line
    if {$::lw::gui && [info exists D($w,built)]} {
        if {$render} { lw::render $w } else { lw::updateStatus $w }
    }
    return $reply
}

proc lw::state {w key} { variable D; return [dict get $D($w,state) $key] }

proc lw::documentText {w} {
    set text ""
    foreach run [lw::state $w runs] { append text [dict get $run text] }
    return $text
}

# A user action: synchronizes the selection first, reports refusals in a dialog.
proc lw::command {w json {render 1}} {
    if {$::lw::gui} { lw::syncSelection $w }
    if {[catch {lw::call $w $json $render} message options]} {
        lw::showError $message $options
        return 0
    }
    return 1
}

proc lw::showError {message {options {}}} {
    if {$options ne "" && [dict get $options -errorcode] ne "LEANWRITE"} {
        set message "$message\n\n[dict get $options -errorinfo]"
    }
    if {$::lw::testing || !$::lw::gui} { error $message }
    tk_messageBox -icon warning -title LeanWrite -message "LeanWrite could not complete that action" -detail $message
}

# ---------------------------------------------------------------------------------
# Files

proc lw::extension {path} { return [string tolower [string trimleft [file extension $path] .]] }
proc lw::isNative {ext} { return [expr {$ext in {leanwrite leanword lword}}] }

proc lw::readBounded {path limit what} {
    if {![file isfile $path]} { error "Expected a single document file." }
    if {[file size $path] > $limit} { error "LeanWrite opens $what files up to [expr {$limit / 1000000}] MB." }
    set f [open $path rb]
    try { set data [read $f [expr {$limit + 1}]] } finally { close $f }
    if {[string length $data] > $limit} { error "LeanWrite opens $what files up to [expr {$limit / 1000000}] MB." }
    return $data
}

# Write bytes beside the target, keep a .bak of the previous file, then replace it.
proc lw::writeAtomic {path bytes {backup 1}} {
    if {$backup && [file exists $path]} {
        if {[file size $path] > 10000000} { error "Refusing to overwrite a file larger than 10 MB." }
        lw::writeAtomic $path.bak [lw::readBounded $path 10000000 backup] 0
    }
    set temp "$path.lw[pid][incr ::lw::serial].tmp"
    set f [open $temp wb]
    try {
        puts -nonewline $f $bytes
        close $f
        file rename -force $temp $path
    } on error {message options} {
        catch {close $f}
        catch {file delete $temp}
        return -options $options $message
    }
}

# JSON text from disk as one protocol line (JSON strings cannot hold raw newlines).
proc lw::jsonLine {bytes} {
    set text [encoding convertfrom utf-8 $bytes]
    if {[catch {lw_json_parse $text}]} { error "Invalid LeanWrite document." }
    return [string map [list \r\n " " \n " " \r " "] $text]
}

proc lw::openPath {w path} {
    variable D
    set ext [lw::extension $path]
    if {[lw::isNative $ext]} {
        set file [lw::jsonLine [lw::readBounded $path 10000000 LeanWrite]]
        set D($w,format) native
        lw::call $w [lw::op openNative file [list r $file]]
    } elseif {$ext eq "rtf"} {
        set rtf [encoding convertfrom iso8859-1 [lw::readBounded $path 2000000 RTF]]
        set D($w,format) rtf
        lw::call $w [lw::op open rtf [list s $rtf]]
    } elseif {$ext eq "txt"} {
        set text [encoding convertfrom utf-8 [lw::readBounded $path 10000000 text]]
        set runs "\[[lw::obj text [list s $text] style {r {{}}}]\]"
        set D($w,format) txt
        lw::call $w [lw::op openInterchange runs [list r $runs]]
    } else {
        error "Unsupported document format. On Linux and Windows LeanWrite opens .leanwrite, .rtf and .txt files."
    }
    set D($w,file) [file normalize $path]
    if {$::lw::gui} { lw::updateStatus $w }
}

proc lw::hasStructure {w} {
    set page [lw::state $w page]
    if {[llength [lw::state $w annotations]] || [llength [lw::state $w styles]] || [llength [lw::state $w revisions]]
        || [lw::state $w tracking] || [dict get $page header] ne "" || [dict get $page footer] ne ""} { return 1 }
    return 0
}

proc lw::isRich {w} {
    foreach run [lw::state $w runs] {
        set s [dict get $run style]
        if {[dict get $s bold] || [dict get $s italic] || [dict get $s underline] || [dict get $s font] ne "Helvetica"
            || [dict get $s size] != 24 || [dict get $s color] ne "auto" || [dict get $s alignment] ne "left"
            || [dict get $s indent] || [dict get $s firstIndent] || [dict get $s rightIndent]
            || [dict get $s spaceBefore] || [dict get $s spaceAfter] || [dict get $s lineSpacing] != 240} { return 1 }
    }
    return 0
}

# Save to $path in the format its extension names. Returns 1 when saved.
proc lw::savePath {w path {confirmLossy 1}} {
    variable D
    set path [file normalize $path]
    foreach other $::lw::docs {
        if {$other ne $w && $D($other,file) eq $path} {
            error "That file is already open in another LeanWrite window. Choose a different filename."
        }
    }
    set ext [lw::extension $path]
    if {[lw::isNative $ext]} {
        set reply [lw::call $w [lw::op exportNative] 0]
        set file [lw_json_raw $D($w,line) file]
        if {[string length $file] > 10000000} { error "LeanWrite documents are limited to 10 MB." }
        lw::writeAtomic $path [encoding convertto utf-8 $file]
        set format native
    } elseif {$ext eq "rtf"} {
        set reply [lw::call $w [lw::op export] 0]
        set rtf [dict get $reply rtf]
        if {![string is ascii $rtf]} { error "The Lean RTF writer returned invalid non-ASCII output." }
        if {[string length $rtf] > 2000000} { error "This document's RTF exceeds the limit of 2 MB. Shorten it before saving." }
        lw::writeAtomic $path $rtf
        set format rtf
    } elseif {$ext eq "txt"} {
        if {$confirmLossy && ([lw::hasStructure $w] || [lw::isRich $w]) && ![lw::confirmLossy]} {
            error "Conversion cancelled; use .leanwrite to preserve the complete document."
        }
        lw::writeAtomic $path [encoding convertto utf-8 [lw::documentText $w]]
        set format txt
    } else {
        error "Choose .leanwrite, .rtf or .txt."
    }
    lw::dropRecovery $w
    lw::call $w [lw::op saved] 0
    set D($w,file) $path
    set D($w,format) $format
    if {$::lw::gui} { lw::updateStatus $w }
    return 1
}

proc lw::confirmLossy {} {
    if {!$::lw::gui || $::lw::testing} { return 0 }
    return [expr {[tk_messageBox -icon question -type okcancel -title LeanWrite -message "Save a converted copy?" \
        -detail "Plain text keeps only the characters. Formatting, document structure, review information and page settings are not saved. Use the native .leanwrite format to keep all LeanWrite features."] eq "ok"}]
}

# ---------------------------------------------------------------------------------
# Recovery snapshots (every ten seconds while a window has unsaved changes)

proc lw::recoveryDir {} {
    if {$::lw::windows && [info exists ::env(LOCALAPPDATA)]} {
        return [file join $::env(LOCALAPPDATA) LeanWrite Recovery]
    }
    if {[info exists ::env(XDG_DATA_HOME)] && $::env(XDG_DATA_HOME) ne ""} {
        return [file join $::env(XDG_DATA_HOME) LeanWrite Recovery]
    }
    return [file join [file home] .local share LeanWrite Recovery]
}

proc lw::writeRecovery {w} {
    variable D
    if {![info exists D($w,chan)]} return
    after 10000 [list lw::writeRecovery $w]
    if {![lw::state $w dirty]} { lw::dropRecovery $w; return }
    if {[catch {
        if {$D($w,recovery) eq ""} {
            file mkdir [lw::recoveryDir]
            set D($w,recovery) [file join [lw::recoveryDir] "[clock milliseconds]-[pid]-[incr ::lw::serial].leanwrite"]
        }
        lassign [lw::engineCall $D($w,chan) [lw::op exportNative]] reply line
        lw::writeAtomic $D($w,recovery) [encoding convertto utf-8 [lw_json_raw $line file]] 0
    } message]} {
        catch {$w.status configure -text "Recovery copy failed: $message"}
    }
}

proc lw::dropRecovery {w} {
    variable D
    if {$D($w,recovery) ne ""} { catch {file delete $D($w,recovery)} }
}

# ---------------------------------------------------------------------------------
# Rendering the snapshot into a Tk text widget

proc lw::idx {n} { return "1.0 + $n indices" }
proc lw::count {real index} {
    set n [$real count -indices 1.0 $index]
    return [expr {$n eq "" ? 0 : $n}]
}

proc lw::points {twips} { return [format %.2fp [expr {$twips / 20.0}]] }

# The tag (and font) for one engine Style, created on first use in this widget.
proc lw::styleTag {w style} {
    variable D
    variable Fonts
    set key [list]
    foreach k {font size bold italic underline color alignment indent firstIndent rightIndent lineSpacing lineMultiple spaceBefore spaceAfter} {
        lappend key [dict get $style $k]
    }
    set tag [lsearch -exact -inline -index 1 $D($w,styles) $key]
    if {$tag ne ""} { return [lindex $tag 0] }
    lassign $key family size bold italic underline color alignment indent first right spacing multiple before after
    set points [expr {$size / 2.0}]
    if {$points == int($points)} { set points [expr {int($points)}] }
    if {![info exists Fonts($key)]} {
        set Fonts($key) [font create -family $family -size $points \
            -weight [expr {$bold ? "bold" : "normal"}] -slant [expr {$italic ? "italic" : "roman"}] \
            -underline [expr {$underline ? 1 : 0}]]
    }
    set tag "style[llength $D($w,styles)]"
    lappend D($w,styles) [list $tag $key]
    set real ::lw::tk$w.text
    set ink [expr {[string match #?????? $color] ? $color : "#000000"}]
    # Line spacing: a multiple of single spacing or an "at least" height, both as extra space
    # above every display line (Tk has no line-height property).
    set single [expr {$points * 1.2}]
    if {$multiple} {
        set extra [expr {max(0.0, ($spacing / 240.0 - 1.0) * $single)}]
    } else {
        set extra [expr {max(0.0, $spacing / 20.0 - $single)}]
    }
    set justify [expr {$alignment in {center right} ? $alignment : "left"}]
    $real tag configure $tag -font $Fonts($key) -foreground $ink -justify $justify \
        -lmargin1 [lw::points [expr {max(0, $indent + $first)}]] -lmargin2 [lw::points [expr {max(0, $indent)}]] \
        -rmargin [lw::points $right] -spacing1 [format %.2fp [expr {$before / 20.0 + $extra}]] \
        -spacing2 [format %.2fp $extra] -spacing3 [lw::points $after]
    return $tag
}

proc lw::render {w} {
    variable D
    set real ::lw::tk$w.text
    set line $D($w,line)
    set signature ""
    foreach key {runs annotations revisions} { append signature [lw_json_raw $line $key] }
    set D($w,applying) 1
    try {
        if {$signature ne $D($w,signature)} {
            set D($w,signature) $signature
            set view [lindex [$real yview] 0]
            $real delete 1.0 end
            foreach image $D($w,images) { catch {image delete $image} }
            set D($w,images) {}
            set chunks {}
            foreach run [lw::state $w runs] {
                lappend chunks [dict get $run text] [list [lw::styleTag $w [dict get $run style]]]
            }
            if {[llength $chunks]} { $real insert end {*}$chunks }
            foreach {a b} [$real search -all -regexp -count lengths "\f" 1.0 end] {}
            foreach index [$real search -all "\f" 1.0 end] { $real tag add pagebreak $index "$index + 1 indices" }
            foreach m [lw::state $w annotations] { lw::renderAnnotation $w $real $m }
            foreach r [lw::state $w revisions] {
                $real tag add revision [lw::idx [dict get $r first]] [lw::idx [dict get $r last]]
            }
            foreach tag {pagebreak table comment link footnote revision sel} { $real tag raise $tag }
            $real yview moveto $view
        }
        $real tag remove sel 1.0 end
        set a [lw::idx [lw::state $w first]]
        set b [lw::idx [lw::state $w last]]
        if {[lw::state $w first] < [lw::state $w last]} { $real tag add sel $a $b }
        $real mark set insert $b
        $real see insert
    } finally {
        set D($w,applying) 0
    }
    lw::updateStatus $w
}

proc lw::renderAnnotation {w real m} {
    variable D
    set a [lw::idx [dict get $m first]]
    set b [lw::idx [dict get $m last]]
    switch -- [dict get $m kind] {
        link     { $real tag add link $a $b }
        comment  { $real tag add comment $a $b }
        footnote { $real tag add footnote $a $b }
        table    { $real tag add table $a $b }
        image {
            # Tk decodes PNG and GIF; other images keep their placeholder character.
            if {[catch {image create photo -data [dict get $m data]} source]} return
            set width [winfo fpixels $w.text [dict get $m level]p]
            set factor [expr {max(1, int(ceil([image width $source] / max(1.0, $width))))}]
            if {$factor > 1} {
                set image [image create photo]
                $image copy $source -subsample $factor $factor
                image delete $source
            } else {
                set image $source
            }
            lappend D($w,images) $image
            set style [$real tag names $a]
            $real delete $a
            $real image create $a -image $image -align baseline -padx 2
        }
    }
}

proc lw::updateStatus {w} {
    variable D
    if {![info exists D($w,built)]} return
    set dirty [lw::state $w dirty]
    set name [expr {$D($w,file) ne "" ? [file tail $D($w,file)] : $D($w,untitled)}]
    wm title $w "[expr {$dirty ? "• " : ""}]$name — LeanWrite"
    set status "[lw::state $w characters] characters   ·   [expr {$dirty ? "Unsaved changes" : ($D($w,file) ne "" ? "Saved" : "New document")}]   ·   LeanWrite"
    if {$D($w,format) eq "txt"} { append status "   ·   Plain text file" }
    if {[lw::state $w tracking]} { append status "   ·   Tracking changes" }
    $w.status configure -text $status
    set style [lw::state $w typing]
    set D($w,ui,updating) 1
    foreach k {bold italic underline} { set D($w,ui,$k) [dict get $style $k] }
    set D($w,ui,font) [dict get $style font]
    set size [expr {[dict get $style size] / 2.0}]
    set D($w,ui,size) [expr {$size == int($size) ? int($size) : $size}]
    set D($w,ui,align) [dict get $style alignment]
    set color [dict get $style color]
    $w.tools.color configure -background [expr {[string match #?????? $color] ? $color : "#000000"}]
    set D($w,ui,updating) 0
    lw::updateWindowMenus
}

# ---------------------------------------------------------------------------------
# Selection and editing through the Text class bindings

proc lw::widgetSelection {w} {
    set real ::lw::tk$w.text
    if {[llength [$real tag ranges sel]]} {
        return [list [lw::count $real sel.first] [lw::count $real sel.last]]
    }
    set n [lw::count $real insert]
    return [list $n $n]
}

proc lw::syncSelection {w} {
    variable D
    if {![info exists D($w,applying)] || $D($w,applying)} return
    lassign [lw::widgetSelection $w] a b
    if {$a == [lw::state $w first] && $b == [lw::state $w last]} return
    if {[catch {lw::call $w [lw::op select first [list n $a] last [list n $b]] 0} message options]} {
        lw::showError $message $options
    }
}

proc lw::replace {w a b text} {
    set length [lw::state $w characters]
    set b [expr {min($b, $length)}]
    set a [expr {min($a, $b)}]
    if {$a == $b && $text eq ""} return
    lw::command $w [lw::op replace first [list n $a] last [list n $b] text [list s $text]]
}

# The text widget's command: edits go to Lean; everything else to Tk.
proc lw::proxy {w args} {
    variable D
    set real ::lw::tk$w.text
    if {$D($w,applying)} { return [$real {*}$args] }
    switch -- [lindex $args 0] {
        insert {
            set text ""
            foreach {chars tags} [lrange $args 2 end] { append text $chars }
            if {$text eq ""} return
            set n [lw::count $real [lindex $args 1]]
            lw::replace $w $n $n $text
        }
        delete {
            set first [$real index [lindex $args 1]]
            set last [expr {[llength $args] > 2 ? [$real index [lindex $args 2]] : [$real index "$first + 1 indices"]}]
            lw::replace $w [lw::count $real $first] [lw::count $real $last] ""
        }
        replace {
            set text ""
            foreach {chars tags} [lrange $args 3 end] { append text $chars }
            lw::replace $w [lw::count $real [lindex $args 1]] [lw::count $real [lindex $args 2]] $text
        }
        edit {
            switch -- [lindex $args 1] {
                undo { lw::command $w [lw::op undo] }
                redo { lw::command $w [lw::op redo] }
                default { return [$real {*}$args] }
            }
        }
        default { return [$real {*}$args] }
    }
    return
}

# Typing replaces the selection in one request (Tk would delete, then insert).
proc lw::typed {w text} {
    if {$text eq ""} return
    set real ::lw::tk$w.text
    if {[llength [$real tag ranges sel]] && [$real compare sel.first <= insert] && [$real compare sel.last >= insert]} {
        lw::replace $w [lw::count $real sel.first] [lw::count $real sel.last] $text
    } else {
        set n [lw::count $real insert]
        lw::replace $w $n $n $text
    }
}

proc lw::installTextHooks {} {
    if {[info commands ::lw::origTextInsert] ne ""} return
    rename ::tk::TextInsert ::lw::origTextInsert
    proc ::tk::TextInsert {t s args} {
        if {[info exists ::lw::Doc($t)]} {
            lw::typed $::lw::Doc($t) $s
            return
        }
        ::lw::origTextInsert $t $s {*}$args
    }
}

# ---------------------------------------------------------------------------------
# Clipboard

proc lw::copy {w {cut 0}} {
    lw::syncSelection $w
    if {[lw::state $w first] == [lw::state $w last]} { bell; return }
    if {[catch {lw::call $w [lw::op exportSelection] 0} reply options]} { lw::showError $reply $options; return }
    clipboard clear -displayof $w
    clipboard append -displayof $w -- [dict get $reply text]
    if {$cut} { lw::replace $w [lw::state $w first] [lw::state $w last] "" }
}

proc lw::paste {w} {
    if {[catch {clipboard get -displayof $w} text]} { bell; return }
    lw::syncSelection $w
    lw::replace $w [lw::state $w first] [lw::state $w last] $text
}

# ---------------------------------------------------------------------------------
# Actions

proc lw::fmt {w kind} { lw::command $w [lw::op format kind [list s $kind]]; focus $w.text }
proc lw::align {w alignment} { lw::command $w [lw::op paragraph alignment [list s $alignment]]; focus $w.text }
proc lw::makeList {w kind} { lw::command $w [lw::op list kind [list s $kind]]; focus $w.text }

proc lw::changeFamily {w} {
    variable D
    if {$D($w,ui,updating)} return
    set family [string trim $D($w,ui,font)]
    if {$family eq ""} return
    lw::command $w [lw::op setStyle font [list s $family]]
    focus $w.text
}

proc lw::changeSize {w} {
    variable D
    if {$D($w,ui,updating)} return
    set size [string trim $D($w,ui,size)]
    if {![string is double -strict $size] || $size < 1 || $size > 200} {
        lw::showError "Choose a font size from 1 to 200 points."
        lw::updateStatus $w
        return
    }
    lw::command $w [lw::op setStyle size [list n [expr {round($size * 2)}]]]
    focus $w.text
}

proc lw::chooseColor {w} {
    set style [lw::state $w typing]
    set current [expr {[string match #?????? [dict get $style color]] ? [dict get $style color] : "#000000"}]
    set color [tk_chooseColor -parent $w -initialcolor $current -title "Text color"]
    if {$color eq ""} return
    lassign [winfo rgb $w $color] r g b
    set hex [format #%02x%02x%02x [expr {$r / 257}] [expr {$g / 257}] [expr {$b / 257}]]
    lw::command $w [lw::op setStyle color [list s $hex]]
}

proc lw::automaticColor {w} { lw::command $w [lw::op setStyle color {s auto}] }

proc lw::undo {w} { lw::command $w [lw::op undo] }
proc lw::redo {w} { lw::command $w [lw::op redo] }

proc lw::selectAll {w} {
    set real ::lw::tk$w.text
    $real tag add sel 1.0 end-1c
    $real mark set insert end-1c
    lw::syncSelection $w
}

proc lw::paragraph {w} {
    lw::syncSelection $w
    set style [lw::state $w typing]
    set keys {indent firstIndent rightIndent spaceBefore spaceAfter}
    set values {}
    foreach key $keys { lappend values [expr {[dict get $style $key] / 20.0}] }
    set multiple [dict get $style lineMultiple]
    lappend values [expr {$multiple ? "multiple" : "at least"}] \
        [expr {[dict get $style lineSpacing] / ($multiple ? 240.0 : 20.0)}]
    set result [lw::ask $w "Paragraph formatting" \
        "Applies to every paragraph touched by the selection. Indents and spacing are in points." \
        {"Left indent" "First-line offset" "Right indent" "Space before" "Space after" "Line spacing: multiple / at least" "Line spacing amount"} \
        $values {6 {multiple {at least}}}]
    if {$result eq ""} return
    set args {}
    foreach key $keys value [lrange $result 0 4] i {0 1 2 3 4} {
        if {![string is double -strict $value] || abs($value) > 720 || ($i > 1 && $value < 0)} {
            lw::showError "Enter valid point values between -720 and 720; right indent and paragraph spacing cannot be negative."
            return
        }
        lappend args $key [list n [expr {round($value * 20)}]]
    }
    set multiple [expr {[lindex $result 5] ne "at least"}]
    set amount [lindex $result 6]
    if {![string is double -strict $amount] || $amount <= 0 || $amount > 720} {
        lw::showError "Enter a positive line spacing value."
        return
    }
    lappend args lineMultiple [list b $multiple] lineSpacing [list n [expr {round($amount * ($multiple ? 240 : 20))}]]
    lw::command $w [lw::op paragraph {*}$args]
}

proc lw::pageLayout {w} {
    set page [lw::state $w page]
    set keys {width height left right top bottom header footer numbers}
    set values {}
    foreach key $keys { lappend values [dict get $page $key] }
    set result [lw::ask $w "Page layout" "Dimensions in whole points. Saved in .leanwrite documents." \
        {Width Height "Left margin" "Right margin" "Top margin" "Bottom margin" Header Footer "Page numbers (0/1)"} $values]
    if {$result eq ""} return
    set args {}
    foreach key $keys value $result i {0 1 2 3 4 5 6 7 8} {
        if {$i < 6 || $i == 8} {
            if {![string is entier -strict $value] || $value < 0 || ($i == 8 && $value > 1)} {
                lw::showError "Enter nonnegative whole numbers for dimensions, and 0 or 1 for page numbers."
                return
            }
            lappend args $key [list [expr {$i == 8 ? "b" : "n"}] $value]
        } else {
            lappend args $key [list s $value]
        }
    }
    lw::command $w [lw::op page {*}$args]
}

proc lw::pageBreak {w} {
    lw::syncSelection $w
    lw::replace $w [lw::state $w first] [lw::state $w last] "\f"
}

proc lw::annotate {w kind title} {
    lw::syncSelection $w
    set result [lw::ask $w $title "" {"Text / name"} {""}]
    if {$result eq ""} return
    lw::command $w [lw::op annotate kind [list s $kind] text [list s [lindex $result 0]]]
}

proc lw::heading {w} {
    lw::syncSelection $w
    set result [lw::ask $w "Mark selected text as a heading" "" {"Level (1–6)"} {1}]
    if {$result eq ""} return
    set level [lindex $result 0]
    if {![string is entier -strict $level] || $level < 1 || $level > 6} { lw::showError "Heading level must be 1 to 6."; return }
    if {[lw::state $w first] == [lw::state $w last]} { lw::showError "Select the heading text first."; return }
    lw::command $w [lw::op annotate kind {s heading} level [list n $level]]
}

proc lw::footnote {w} {
    lw::syncSelection $w
    set result [lw::ask $w "Insert page-bottom footnote" "" {"Note text"} {""}]
    if {$result eq ""} return
    lw::command $w [lw::op insertFootnote text [list s [lindex $result 0]]]
}

proc lw::reference {w} {
    lw::syncSelection $w
    set result [lw::ask $w "Insert text from a bookmark" "" {"Bookmark name"} {""}]
    if {$result eq ""} return
    lw::command $w [lw::op insertReference target [list s [lindex $result 0]]]
}

proc lw::table {w} {
    lw::syncSelection $w
    set result [lw::ask $w "Insert a table" "" {"Rows (1–100)" "Columns (1–20)"} {3 2}]
    if {$result eq ""} return
    lassign $result rows columns
    if {![string is entier -strict $rows] || ![string is entier -strict $columns]} { lw::showError "Enter whole numbers."; return }
    lw::command $w [lw::op insertTable rows [list n $rows] columns [list n $columns]]
}

proc lw::insertImage {w} {
    set path [tk_getOpenFile -parent $w -title "Insert image" -filetypes {{"PNG or JPEG image" {.png .jpg .jpeg}}}]
    if {$path eq ""} return
    if {[catch {
        if {[file size $path] > 3000000} { error "Images must be at most 3 MB." }
        set data [lw::readBounded $path 3000000 image]
        if {![string match "\x89PNG*" $data] && ![string match "\xff\xd8\xff*" $data]} { error "Choose a PNG or JPEG image." }
    } message]} { lw::showError $message; return }
    set result [lw::ask $w "Image caption and display width" "" {"Caption / alt text" "Width (points, 1–480)"} {"" 240}]
    if {$result eq ""} return
    lassign $result caption width
    if {![string is entier -strict $width] || $width < 1 || $width > 480} { lw::showError "Width must be 1 to 480 points."; return }
    lw::command $w [lw::op insertImage data [list s [binary encode base64 $data]] caption [list s $caption] width [list n $width]]
}

proc lw::defineStyle {w} {
    lw::syncSelection $w
    set result [lw::ask $w "Save current formatting as a named preset" "" {Name "Paragraph preset (0/1)"} {"My Style" 1}]
    if {$result eq ""} return
    set patch [lw_json_raw $::lw::D($w,line) typing]
    lw::command $w [lw::op defineStyle name [list s [lindex $result 0]] paragraph [list b [string is true -strict [lindex $result 1]]] patch [list r $patch]]
}

proc lw::applyStyle {w} {
    set names {}
    foreach s [lw::state $w styles] { lappend names [dict get $s name] }
    if {![llength $names]} { lw::showError "Define a named style first (Format > Define Named Style)."; return }
    set result [lw::ask $w "Apply named style" "Presets: [join $names {, }]" {Name} [list [lindex $names 0]] [list 0 $names]]
    if {$result eq ""} return
    lw::command $w [lw::op applyNamedStyle name [list s [lindex $result 0]]]
}

proc lw::toggleTracking {w} { lw::command $w [lw::op tracking enabled [list b [expr {![lw::state $w tracking]}]]] }

proc lw::reviewChanges {w} {
    set changes [lw::state $w revisions]
    if {![llength $changes]} { lw::showError "There are no pending tracked text changes."; return }
    set r [lindex $changes 0]
    if {![lw::command $w [lw::op select first [list n [dict get $r first]] last [list n [dict get $r last]]]]} return
    set choice [tk_dialog $w.review "Tracked change [dict get $r id]" "Previous text: [dict get $r deleted]" questhead 0 Accept Reject Cancel]
    if {$choice < 0 || $choice == 2} return
    lw::command $w [lw::op review id [list n [dict get $r id]] accept [list b [expr {$choice == 0}]]]
}

proc lw::outline {w} {
    set entries {}
    foreach m [lw::state $w outline] { lappend entries "[dict get $m id]: [dict get $m text]" }
    set result [lw::ask $w "Outline / Go To" [expr {[llength $entries] ? [join $entries \n] : "No headings, bookmarks, or sections yet"}] {"Go to ID"} {""}]
    if {$result eq ""} return
    foreach m [lw::state $w outline] {
        if {[dict get $m id] eq [string trim [lindex $result 0]]} {
            lw::command $w [lw::op select first [list n [dict get $m first]] last [list n [dict get $m last]]]
            return
        }
    }
}

proc lw::inspect {w} {
    set entries {}
    foreach m [lw::state $w annotations] {
        set text [dict get $m text]
        if {[dict get $m kind] eq "image"} { set text "image, [dict get $m level] pt: $text" }
        lappend entries "[dict get $m id] [dict get $m kind]: [string range $text 0 80]"
    }
    set result [lw::ask $w "Inspect / Remove Annotations" [expr {[llength $entries] ? [join $entries \n] : "No annotations"}] {"Delete ID (blank = keep)"} {""}]
    if {$result eq "" || [string trim [lindex $result 0]] eq ""} return
    set id [string trim [lindex $result 0]]
    if {![string is entier -strict $id]} { lw::showError "Enter an annotation number."; return }
    lw::command $w [lw::op removeAnnotation id [list n $id]]
}

proc lw::mailMerge {w} {
    set input [tk_getOpenFile -parent $w -title "Choose a JSON array of records, such as \[{\"Name\":\"Ada\"}\]" -filetypes {{JSON {.json}}}]
    if {$input eq ""} return
    if {[catch {
        set records [lw::jsonLine [lw::readBounded $input 1000000 merge-input]]
        if {![string match {\[*} [string trim $records]]} { error "Choose a JSON array of records." }
        lw::call $w [lw::op mailMerge records [list r $records]] 0
        set files [lw_json_items [lw_json_raw $::lw::D($w,line) files]]
    } message options]} { lw::showError $message $options; return }
    set parent [tk_chooseDirectory -parent $w -title "Choose a parent folder for the merged documents" -mustexist 1]
    if {$parent eq ""} return
    set name "Merge-[clock format [clock seconds] -format %Y%m%d-%H%M%S]-[pid]"
    set staging [file join $parent .$name]
    if {[catch {
        file mkdir $staging
        set i 0
        foreach file $files {
            lw::writeAtomic [file join $staging [format Document-%04d.leanwrite [incr i]]] [encoding convertto utf-8 $file] 0
        }
        file rename $staging [file join $parent $name]
    } message]} {
        catch {file delete -force $staging}
        lw::showError $message
        return
    }
    tk_messageBox -parent $w -title LeanWrite -message "Mail merge finished" -detail "[llength $files] documents in [file join $parent $name]"
}

# ---------------------------------------------------------------------------------
# Find and replace

proc lw::showFind {w} {
    variable D
    set f $w.find
    if {[winfo exists $f]} { wm deiconify $f; raise $f; focus $f.query; return }
    toplevel $f
    wm title $f "Find and Replace"
    wm transient $f $w
    wm resizable $f 1 0
    set D($w,find,query) [expr {[info exists D($w,find,query)] ? $D($w,find,query) : ""}]
    set D($w,find,replacement) ""
    set D($w,find,case) 1
    set D($w,find,status) "Literal search; wraps at the end of the document."
    ttk::frame $f.body -padding 12
    ttk::label $f.body.l1 -text Find
    ttk::entry $f.query -textvariable ::lw::D($w,find,query) -width 50
    ttk::label $f.body.l2 -text Replace
    ttk::entry $f.replacement -textvariable ::lw::D($w,find,replacement) -width 50
    ttk::checkbutton $f.body.case -text "Match case" -variable ::lw::D($w,find,case)
    ttk::frame $f.body.buttons
    foreach {name label action} {previous Previous {lw::find $w 1} next Next {lw::find $w 0} one Replace {lw::replaceMatch $w} all {Replace All} {lw::replaceAll $w}} {
        ttk::button $f.body.buttons.$name -text $label -command [string map [list \$w $w] $action]
        pack $f.body.buttons.$name -side left -padx 3
    }
    ttk::label $f.body.status -textvariable ::lw::D($w,find,status) -foreground #555
    grid $f.body.l1 $f.query -sticky we -pady 3 -in $f.body
    grid $f.body.l2 $f.replacement -sticky we -pady 3 -in $f.body
    grid x $f.body.case -sticky w -in $f.body
    grid x $f.body.buttons -sticky w -pady 6 -in $f.body
    grid $f.body.status - -sticky w -in $f.body
    grid columnconfigure $f.body 1 -weight 1
    pack $f.body -fill both -expand 1
    bind $f.query <Return> [list lw::find $w 0]
    bind $f <Escape> [list wm withdraw $f]
    wm protocol $f WM_DELETE_WINDOW [list wm withdraw $f]
    focus $f.query
}

proc lw::canSearch {w} {
    variable D
    if {![info exists D($w,find,query)] || $D($w,find,query) eq ""} { lw::showFind $w; return 0 }
    lw::syncSelection $w
    return 1
}

proc lw::find {w backwards} {
    variable D
    if {![lw::canSearch $w]} return
    if {[lw::command $w [lw::op find query [list s $D($w,find,query)] caseSensitive [list b $D($w,find,case)] backwards [list b $backwards]]]} {
        set s $D($w,state)
        set D($w,find,status) [expr {[dict get $s found]
            ? "[dict get $s matchCount] matches — selected the [expr {$backwards ? "previous" : "next"}] match."
            : "No matches."}]
    }
}

proc lw::replaceMatch {w} {
    variable D
    if {![lw::canSearch $w]} return
    if {[lw::command $w [lw::op replaceMatch query [list s $D($w,find,query)] replacement [list s $D($w,find,replacement)] caseSensitive [list b $D($w,find,case)]]]} {
        set D($w,find,status) [expr {[lw::state $w replaced] ? "Replaced the selected match. Use Next to continue." : "Select a match with Next before replacing."}]
    }
}

proc lw::replaceAll {w} {
    variable D
    if {![lw::canSearch $w]} return
    if {[lw::command $w [lw::op replaceAll query [list s $D($w,find,query)] replacement [list s $D($w,find,replacement)] caseSensitive [list b $D($w,find,case)]]]} {
        set D($w,find,status) "Replaced [lw::state $w replaced] matches. Undo restores them together."
    }
}

# ---------------------------------------------------------------------------------
# A small modal form: returns the entered values, or "" when cancelled.
# choices: {index list ...} makes field <index> a read-only choice.

proc lw::ask {w title message labels values {choices {}}} {
    variable D
    set f $w.ask
    catch {destroy $f}
    toplevel $f
    wm title $f $title
    wm transient $f $w
    ttk::frame $f.body -padding 14
    pack $f.body -fill both -expand 1
    set row 0
    if {$message ne ""} {
        ttk::label $f.body.message -text $message -wraplength 460 -justify left
        grid $f.body.message - -sticky w -pady {0 10}
        incr row
    }
    set i 0
    foreach label $labels value $values {
        set D($w,ask,$i) $value
        ttk::label $f.body.l$i -text $label
        if {[dict exists $choices $i]} {
            ttk::combobox $f.body.e$i -textvariable ::lw::D($w,ask,$i) -values [dict get $choices $i] -state readonly -width 36
        } else {
            ttk::entry $f.body.e$i -textvariable ::lw::D($w,ask,$i) -width 38
        }
        grid $f.body.l$i $f.body.e$i -sticky we -pady 3 -padx {0 8}
        incr i
    }
    ttk::frame $f.body.buttons
    ttk::button $f.body.buttons.ok -text OK -default active -command [list set ::lw::D($w,ask,result) ok]
    ttk::button $f.body.buttons.cancel -text Cancel -command [list set ::lw::D($w,ask,result) cancel]
    pack $f.body.buttons.cancel $f.body.buttons.ok -side right -padx 4
    grid $f.body.buttons - -sticky e -pady {12 0}
    grid columnconfigure $f.body 1 -weight 1
    bind $f <Return> [list set ::lw::D($w,ask,result) ok]
    bind $f <Escape> [list set ::lw::D($w,ask,result) cancel]
    wm protocol $f WM_DELETE_WINDOW [list set ::lw::D($w,ask,result) cancel]
    set D($w,ask,result) ""
    if {$i} { focus $f.body.e0 }
    catch {grab $f}
    vwait ::lw::D($w,ask,result)
    set result {}
    for {set j 0} {$j < $i} {incr j} { lappend result $D($w,ask,$j) }
    set ok [expr {$D($w,ask,result) eq "ok"}]
    destroy $f
    if {[winfo exists $w.text]} { focus $w.text }
    return [expr {$ok ? $result : ""}]
}

# ---------------------------------------------------------------------------------
# Windows, menus and the toolbar

proc lw::guiInit {} {
    lw_tk_init
    set ::lw::gui 1
    wm withdraw .
    lw::installTextHooks
    catch {ttk::style theme use [expr {$::lw::windows ? "vista" : "clam"}]}
    option add *tearOff 0
    foreach {name option} {Bold {-weight bold} Italic {-slant italic} Underline {-underline 1}} {
        font create LW${name}UI {*}[font actual TkDefaultFont] {*}$option
        ttk::style configure LW$name.Toolbutton -font LW${name}UI -anchor center
    }
    lw::bindShortcuts LWDoc
    bind LWDoc <<Copy>> {lw::copy [winfo toplevel %W]; break}
    bind LWDoc <<Cut>> {lw::copy [winfo toplevel %W] 1; break}
    bind LWDoc <<Paste>> {lw::paste [winfo toplevel %W]; break}
    bind LWDoc <<PasteSelection>> {break}
    bind LWDoc <<Undo>> {lw::undo [winfo toplevel %W]; break}
    bind LWDoc <<Redo>> {lw::redo [winfo toplevel %W]; break}
    bind LWDoc <<SelectAll>> {lw::selectAll [winfo toplevel %W]; break}
    bind LWDoc <Button-3> {lw::contextMenu [winfo toplevel %W] %X %Y}
    foreach event {<KeyRelease> <ButtonRelease-1> <<Selection>>} {
        bind LWDoc $event {after idle [list lw::syncSelection [winfo toplevel %W]]}
    }
}

# Shortcuts: Control on Linux and Windows (the Mac app uses Command).
proc lw::shortcutTable {} {
    return {
        <Control-n> lw::newWindow       <Control-o> lw::openDialog
        <Control-s> lw::save            <Control-S> lw::saveAs
        <Control-w> lw::closeDoc        <Control-q> lw::quit
        <Control-z> lw::undo            <Control-Z> lw::redo           <Control-y> lw::redo
        <Control-b> {lw::fmt %w bold}   <Control-i> {lw::fmt %w italic} <Control-u> {lw::fmt %w underline}
        <Control-f> lw::showFind        <Control-g> {lw::find %w 0}     <Control-G> {lw::find %w 1}
        <F3> {lw::find %w 0}            <Shift-F3> {lw::find %w 1}
        <Control-a> lw::selectAll       <Control-Return> lw::pageBreak
    }
}

proc lw::bindShortcuts {tag} {
    foreach {event action} [lw::shortcutTable] {
        if {[llength $action] == 1} { set action "$action %w" }
        bind $tag $event "[string map {%w {[winfo toplevel %W]}} $action]; break"
    }
}

proc lw::newWindow {{from ""}} {
    variable D
    variable docs
    set w .doc[incr ::lw::serial]
    toplevel $w
    wm withdraw $w
    if {[catch {lw::newDoc $w} message options]} {
        destroy $w
        lw::showError $message $options
        return ""
    }
    incr ::lw::untitled
    set D($w,untitled) [expr {$::lw::untitled == 1 ? "Untitled" : "Untitled $::lw::untitled"}]
    lappend docs $w
    lw::buildWindow $w
    lw::render $w
    wm deiconify $w
    focus $w.text
    after 10000 [list lw::writeRecovery $w]
    return $w
}

proc lw::buildWindow {w} {
    variable D
    wm geometry $w 1040x740
    wm minsize $w 760 400
    wm protocol $w WM_DELETE_WINDOW [list lw::closeDoc $w]
    catch {wm iconphoto $w -default lw::icon}
    $w configure -menu [lw::buildMenus $w]
    # Toolbar
    set t $w.tools
    ttk::frame $t -padding {12 8 12 4}
    set D($w,ui,updating) 1
    set families [lsort -dictionary -unique [concat [font families] {Helvetica Times Courier}]]
    ttk::combobox $t.font -textvariable ::lw::D($w,ui,font) -values $families -width 20
    bind $t.font <<ComboboxSelected>> [list lw::changeFamily $w]
    bind $t.font <Return> [list lw::changeFamily $w]
    ttk::spinbox $t.size -textvariable ::lw::D($w,ui,size) -from 1 -to 200 -increment 1 -width 5 -command [list lw::changeSize $w]
    bind $t.size <Return> [list lw::changeSize $w]
    pack $t.font $t.size -side left -padx {0 6}
    foreach k {bold italic underline} label {B I U} {
        ttk::checkbutton $t.$k -text $label -style LW[string totitle $k].Toolbutton -variable ::lw::D($w,ui,$k) -command [list lw::fmt $w $k] -width 2
        pack $t.$k -side left -padx 1
    }
    button $t.color -width 2 -relief raised -bd 1 -background black -activebackground gray30 -command [list lw::chooseColor $w]
    pack $t.color -side left -padx {6 8} -ipady 1
    foreach {value label} {left Left center Center right Right justify Justify} {
        ttk::radiobutton $t.$value -text $label -style Toolbutton -variable ::lw::D($w,ui,align) -value $value -command [list lw::align $w $value]
        pack $t.$value -side left
    }
    ttk::menubutton $t.lists -text Lists -menu $t.lists.m -width 6
    menu $t.lists.m
    $t.lists.m add command -label "Bulleted List" -command [list lw::makeList $w bullet]
    $t.lists.m add command -label "Numbered List" -command [list lw::makeList $w number]
    $t.lists.m add command -label "Remove List" -command [list lw::makeList $w none]
    ttk::button $t.para -text "Paragraph…" -command [list lw::paragraph $w]
    ttk::button $t.find -text "Find…" -command [list lw::showFind $w]
    pack $t.lists $t.para $t.find -side left -padx {8 0}
    set D($w,ui,updating) 0
    # Document canvas: white in every theme, like the Mac app's.
    ttk::frame $w.body -padding {16 4 16 0}
    text $w.text -wrap word -undo 0 -background white -foreground black -insertbackground black \
        -selectbackground #b5d5ff -selectforeground black -inactiveselectbackground #d4e3f7 \
        -padx 48 -pady 30 -borderwidth 1 -relief solid -highlightthickness 0 \
        -font {Helvetica 12} -yscrollcommand [list $w.scroll set] -exportselection 1 -tabs {28p left}
    ttk::scrollbar $w.scroll -orient vertical -command [list $w.text yview]
    pack $w.scroll -in $w.body -side right -fill y
    pack $w.text -in $w.body -side left -fill both -expand 1
    ttk::label $w.status -padding {22 6} -foreground #666
    pack $t -side top -fill x
    pack $w.status -side bottom -fill x
    pack $w.body -side top -fill both -expand 1
    set real ::lw::tk$w.text
    rename $w.text $real
    interp alias {} $w.text {} lw::proxy $w
    set ::lw::Doc($w.text) $w
    bindtags $w.text [list $w.text LWDoc Text $w all]
    $real tag configure link -foreground #1a55c4 -underline 1
    $real tag configure comment -background #fff2a6
    $real tag configure footnote -offset 3p
    $real tag configure table -background #f5f5f5 -relief solid -borderwidth 1 -lmargin1 4p -lmargin2 4p
    $real tag configure revision -background #ccffcc
    $real tag configure pagebreak -foreground #999999 -background #eeeeee
    set D($w,built) 1
}

proc lw::buildMenus {w} {
    set m $w.menu
    menu $m
    foreach {name label} {file File edit Edit format Format insert Insert review Review window Window help Help} {
        menu $m.$name
        $m add cascade -label $label -menu $m.$name -underline 0
    }
    set f $m.file
    $f add command -label New -accelerator Ctrl+N -command lw::newWindow
    $f add command -label "New from Template…" -command [list lw::newFromTemplate $w]
    $f add command -label "Open…" -accelerator Ctrl+O -command [list lw::openDialog $w]
    $f add separator
    $f add command -label Save -accelerator Ctrl+S -command [list lw::save $w]
    $f add command -label "Save As…" -accelerator Ctrl+Shift+S -command [list lw::saveAs $w]
    $f add command -label "Save All" -command lw::saveAll
    $f add command -label Close -accelerator Ctrl+W -command [list lw::closeDoc $w]
    $f add separator
    $f add command -label "Mail Merge from JSON…" -command [list lw::mailMerge $w]
    $f add command -label "Page Layout…" -command [list lw::pageLayout $w]
    $f add separator
    $f add command -label Quit -accelerator Ctrl+Q -command lw::quit
    set e $m.edit
    $e add command -label Undo -accelerator Ctrl+Z -command [list lw::undo $w]
    $e add command -label Redo -accelerator Ctrl+Shift+Z -command [list lw::redo $w]
    $e add separator
    $e add command -label Cut -accelerator Ctrl+X -command [list lw::copy $w 1]
    $e add command -label Copy -accelerator Ctrl+C -command [list lw::copy $w]
    $e add command -label Paste -accelerator Ctrl+V -command [list lw::paste $w]
    $e add command -label "Select All" -accelerator Ctrl+A -command [list lw::selectAll $w]
    $e add separator
    $e add command -label "Find and Replace…" -accelerator Ctrl+F -command [list lw::showFind $w]
    $e add command -label "Find Next" -accelerator Ctrl+G -command [list lw::find $w 0]
    $e add command -label "Find Previous" -accelerator Ctrl+Shift+G -command [list lw::find $w 1]
    set o $m.format
    $o add command -label Bold -accelerator Ctrl+B -command [list lw::fmt $w bold]
    $o add command -label Italic -accelerator Ctrl+I -command [list lw::fmt $w italic]
    $o add command -label Underline -accelerator Ctrl+U -command [list lw::fmt $w underline]
    $o add separator
    $o add command -label "Text Color…" -command [list lw::chooseColor $w]
    $o add command -label "Automatic Text Color" -command [list lw::automaticColor $w]
    $o add command -label "Paragraph…" -command [list lw::paragraph $w]
    menu $o.align
    foreach {value label} {left Left center Center right Right justify Justify} {
        $o.align add command -label $label -command [list lw::align $w $value]
    }
    $o add cascade -label Alignment -menu $o.align
    menu $o.lists
    $o.lists add command -label "Bulleted List" -command [list lw::makeList $w bullet]
    $o.lists add command -label "Numbered List" -command [list lw::makeList $w number]
    $o.lists add command -label "Remove List" -command [list lw::makeList $w none]
    $o add cascade -label Lists -menu $o.lists
    $o add separator
    $o add command -label "Define Named Style…" -command [list lw::defineStyle $w]
    $o add command -label "Apply Named Style…" -command [list lw::applyStyle $w]
    set i $m.insert
    $i add command -label "Page Break" -accelerator Ctrl+Enter -command [list lw::pageBreak $w]
    $i add command -label "Table…" -command [list lw::table $w]
    $i add command -label "Image…" -command [list lw::insertImage $w]
    $i add command -label "Bookmark…" -command [list lw::annotate $w bookmark "Bookmark the selection"]
    $i add command -label "Link…" -command [list lw::annotate $w link "Link selection (https:// or #bookmark)"]
    $i add command -label "Mark Heading…" -command [list lw::heading $w]
    $i add command -label "Table of Contents" -command [list lw::command $w [lw::op insertTOC]]
    $i add command -label "Cross-reference…" -command [list lw::reference $w]
    $i add command -label "Footnote…" -command [list lw::footnote $w]
    $i add command -label "Endnote…" -command [list lw::annotate $w endnote "Endnote (printed in Notes appendix)"]
    $i add command -label "Navigation Section…" -command [list lw::annotate $w section "Named navigation section"]
    set r $m.review
    $r add command -label "Add Comment…" -command [list lw::annotate $w comment "Comment on the selection"]
    $r add command -label "Inspect / Remove Annotations…" -command [list lw::inspect $w]
    $r add command -label "Toggle Track Text Changes" -command [list lw::toggleTracking $w]
    $r add command -label "Accept / Reject Next Change…" -command [list lw::reviewChanges $w]
    $r add command -label "Outline / Go To…" -command [list lw::outline $w]
    $r add command -label "Update Contents and References" -command [list lw::command $w [lw::op updateFields]]
    $m.help add command -label "LeanWrite User Guide" -command lw::guide
    $m.help add command -label "About LeanWrite" -command [list lw::about $w]
    return $m
}

proc lw::updateWindowMenus {} {
    variable D
    foreach w $::lw::docs {
        if {![winfo exists $w.menu.window]} continue
        set menu $w.menu.window
        $menu delete 0 end
        foreach other $::lw::docs {
            set name [expr {$D($other,file) ne "" ? [file tail $D($other,file)] : $D($other,untitled)}]
            $menu add command -label $name -command [list lw::show $other]
        }
    }
}

proc lw::show {w} { wm deiconify $w; raise $w; focus $w.text }

proc lw::contextMenu {w x y} {
    set m $w.context
    if {![winfo exists $m]} {
        menu $m
        $m add command -label Cut -command [list lw::copy $w 1]
        $m add command -label Copy -command [list lw::copy $w]
        $m add command -label Paste -command [list lw::paste $w]
        $m add separator
        $m add command -label "Select All" -command [list lw::selectAll $w]
    }
    tk_popup $m $x $y
}

proc lw::fileTypes {} {
    return {{"LeanWrite documents" {.leanwrite .leanword .lword .rtf .txt}} {"LeanWrite" {.leanwrite}}
            {"Rich Text" {.rtf}} {"Plain text" {.txt}} {"All files" *}}
}

proc lw::openDialog {{w ""}} {
    set paths [tk_getOpenFile -multiple 1 -title "Open" -filetypes [lw::fileTypes] {*}[expr {$w ne "" ? [list -parent $w] : {}}]]
    foreach path $paths { lw::openFile $path }
}

proc lw::openFile {path} {
    variable D
    set path [file normalize $path]
    foreach w $::lw::docs {
        if {$D($w,file) eq $path} { lw::show $w; return $w }
    }
    # Reuse a pristine untitled window, as document apps do.
    set w ""
    foreach candidate $::lw::docs {
        if {$D($candidate,file) eq "" && ![lw::state $candidate dirty] && [lw::state $candidate characters] == 0} { set w $candidate; break }
    }
    set fresh [expr {$w eq ""}]
    if {$fresh} { set w [lw::newWindow]; if {$w eq ""} return }
    if {[catch {lw::openPath $w $path} message options]} {
        if {$fresh} { lw::destroyDoc $w }
        lw::showError $message $options
        return ""
    }
    set D($w,signature) ""
    lw::render $w
    lw::show $w
    return $w
}

proc lw::newFromTemplate {w} {
    set path [tk_getOpenFile -parent $w -title "New from Template" -filetypes {{LeanWrite {.leanwrite .leanword .lword}}}]
    if {$path eq ""} return
    if {[catch {set file [lw::jsonLine [lw::readBounded $path 10000000 LeanWrite]]} message]} { lw::showError $message; return }
    set new [lw::newWindow]
    if {$new ne ""} { lw::command $new [lw::op recoverNative file [list r $file]] }
}

proc lw::save {w} {
    variable D
    if {$D($w,file) eq ""} { return [lw::saveAs $w] }
    if {[catch {lw::savePath $w $D($w,file)} message options]} { lw::showError $message $options; return 0 }
    return 1
}

proc lw::saveAs {w} {
    variable D
    set initial [expr {$D($w,file) ne "" ? [file tail $D($w,file)] : "$D($w,untitled).leanwrite"}]
    set path [tk_getSaveFile -parent $w -title "Save As" -initialfile $initial -defaultextension .leanwrite \
        -filetypes {{LeanWrite {.leanwrite}} {"Rich Text" {.rtf}} {"Plain text" {.txt}}}]
    if {$path eq ""} { return 0 }
    if {[catch {lw::savePath $w $path} message options]} { lw::showError $message $options; return 0 }
    return 1
}

proc lw::saveAll {} {
    foreach w $::lw::docs { if {[lw::state $w dirty] && ![lw::save $w]} break }
}

# 1 when the document may be closed (saved, discarded, or unchanged).
proc lw::canClose {w} {
    variable D
    if {![lw::state $w dirty]} { return 1 }
    lw::show $w
    set name [expr {$D($w,file) ne "" ? [file tail $D($w,file)] : $D($w,untitled)}]
    set choice [tk_dialog $w.confirm LeanWrite "Save changes to “$name”?\n\nYour changes will be lost if you discard them." warning 0 Save Cancel Discard]
    if {$choice == 0} { return [lw::save $w] }
    return [expr {$choice == 2}]
}

proc lw::closeDoc {w} {
    if {![lw::canClose $w]} return
    lw::destroyDoc $w
}

proc lw::destroyDoc {w} {
    variable docs
    lw::dropRecovery $w
    set docs [lsearch -all -inline -not -exact $docs $w]
    catch {interp alias {} $w.text {}}
    unset -nocomplain ::lw::Doc($w.text)
    lw::freeDoc $w
    destroy $w
    lw::updateWindowMenus
    if {![llength $docs] && !$::lw::testing} { exit 0 }
}

proc lw::quit {{w ""}} {
    foreach doc $::lw::docs { if {![lw::canClose $doc]} return }
    foreach doc $::lw::docs { lw::dropRecovery $doc }
    exit 0
}

proc lw::guide {} {
    set guide [file join $::lw_resources LeanWrite.pdf]
    if {![file exists $guide]} { lw::showError "The user guide is not installed."; return }
    if {$::lw::windows} {
        exec {*}[auto_execok start] "" [file nativename $guide] &
    } else {
        exec xdg-open $guide &
    }
}

proc lw::about {w} {
    tk_messageBox -parent $w -title "About LeanWrite" -message "LeanWrite $::lw::version" -detail \
        "A word processor with a Lean core, compiled through C (Lean 4.35.0-rc3).\nEditing, formatting, search, history, document structure and the RTF and native file formats are written in Lean.\nThis $::tcl_platform(os) interface uses Tcl/Tk [info patchlevel]."
}

proc lw::offerRecovery {} {
    set files [glob -nocomplain -types f -directory [lw::recoveryDir] *.leanwrite]
    foreach path [lsort $files] {
        set choice [tk_dialog .recover LeanWrite "An unsaved LeanWrite recovery copy is available.\n\nRecover opens a separate unsaved document. Your original file is not overwritten." questhead 0 Recover "Keep for Later" "Discard Recovery"]
        if {$choice == 0} {
            if {[catch {set file [lw::jsonLine [lw::readBounded $path 10000000 recovery]]} message]} { lw::showError $message; continue }
            set w [lw::newWindow]
            if {$w ne "" && [lw::command $w [lw::op recoverNative file [list r $file]]]} { set ::lw::D($w,recovery) $path }
        } elseif {$choice == 2} {
            file delete $path
        }
    }
}

# ---------------------------------------------------------------------------------
# Self-tests

namespace eval lw::test { variable passed 0 }

proc lw::test::check {condition name} {
    variable passed
    if {![uplevel 1 [list expr $condition]]} { error "FAILED: $name" }
    incr passed
    puts "PASS: $name"
}

proc lw::test::text {w} { return [lw::documentText $w] }

# Engine protocol through this adapter's request, file and recovery code.
proc lw::test::headless {dir} {
    set w doc1
    lw::newDoc $w
    check {[lw::state $w characters] == 0 && ![lw::state $w dirty]} "new document is empty and clean"
    lw::call $w [lw::op replace first {n 0} last {n 0} text [list s "Hello wörld 😀\nSecond line"]]
    check {[text $w] eq "Hello wörld 😀\nSecond line"} "Unicode text round-trips through JSON (emoji is one character)"
    check {[lw::state $w characters] == 25 && [lw::state $w dirty]} "characters are Unicode scalar values"
    lw::call $w [lw::op select first {n 0} last {n 5}]
    lw::call $w [lw::op format kind {s bold}]
    set runs [lw::state $w runs]
    check {[llength $runs] == 2 && [dict get [lindex $runs 0] style bold] && [dict get [lindex $runs 0] text] eq "Hello"} "bold applies to the selection only"
    lw::call $w [lw::op setStyle font {s {Times New Roman}} size {n 36} color {s #cc2233}]
    check {[dict get [lindex [lw::state $w runs] 0] style size] == 36} "inline style patch"
    lw::call $w [lw::op paragraph alignment {s center} spaceAfter {n 120}]
    check {[dict get [lindex [lw::state $w runs] 0] style alignment] eq "center"} "paragraph alignment"
    lw::call $w [lw::op undo]
    lw::call $w [lw::op undo]
    lw::call $w [lw::op undo]
    check {![dict get [lindex [lw::state $w runs] 0] style bold]} "undo restores earlier snapshots"
    lw::call $w [lw::op redo]
    check {[dict get [lindex [lw::state $w runs] 0] style bold]} "redo"
    lw::call $w [lw::op find query {s line} caseSensitive {b 1} backwards {b 0}]
    check {[lw::state $w found] && [lw::state $w matchCount] == 1 && [lw::state $w first] == 21} "find selects the match"
    lw::call $w [lw::op replaceAll query {s o} replacement {s 0} caseSensitive {b 1}]
    check {[lw::state $w replaced] == 2 && [string first 0 [text $w]] > 0} "replace all"
    check {[catch {lw::call $w [lw::op find query {s {}}]} message] && $message ne ""} "engine refusals reach the adapter as errors"
    # Native file round trip through disk
    set native [file join $dir test.leanwrite]
    lw::savePath $w $native
    check {![lw::state $w dirty] && [file exists $native]} "save as .leanwrite"
    set before [text $w]
    lw::newDoc doc2
    lw::openPath doc2 $native
    check {[text doc2] eq $before && [lw::state doc2 runs] eq [lw::state $w runs]} "native file reopens identically"
    lw::call doc2 [lw::op replace first {n 0} last {n 0} text {s X}]
    lw::savePath doc2 $native
    check {[file exists $native.bak]} "saving over a file keeps a .bak of the previous one"
    # RTF and plain text
    set rtf [file join $dir test.rtf]
    lw::savePath $w $rtf
    lw::newDoc doc3
    lw::openPath doc3 $rtf
    check {[text doc3] eq $before} "RTF written by Lean reopens with the same text"
    check {[dict get [lindex [lw::state doc3 runs] 0] style bold]} "RTF keeps formatting"
    set txt [file join $dir test.txt]
    lw::savePath doc3 $txt 0
    lw::newDoc doc4
    lw::openPath doc4 $txt
    check {[text doc4] eq $before && ![lw::isRich doc4]} "plain text saves and opens through Lean's interchange validation"
    # Structure: table, footnote, comment, tracked change, named style, image
    lw::call doc4 [lw::op select first {n 0} last {n 0}]
    lw::call doc4 [lw::op insertTable rows {n 2} columns {n 2}]
    check {[llength [lw::state doc4 annotations]] == 1 && [string match "Cell 1,1\n*" [text doc4]]} "insert table"
    lw::call doc4 [lw::op insertFootnote text {s {A note}}]
    lw::call doc4 [lw::op tracking enabled {b 1}]
    lw::call doc4 [lw::op replace first {n 0} last {n 0} text {s Tracked}]
    check {[llength [lw::state doc4 revisions]] == 1} "tracked change recorded"
    set id [dict get [lindex [lw::state doc4 revisions] 0] id]
    lw::call doc4 [lw::op review id [list n $id] accept {b 1}]
    check {[llength [lw::state doc4 revisions]] == 0} "accept a tracked change"
    lw::call doc4 [lw::op tracking enabled {b 0}]
    set png iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR4nGP4z8DwHwAFAAH/iZk9HQAAAABJRU5ErkJggg==
    lw::call doc4 [lw::op select first {n 0} last {n 0}]
    lw::call doc4 [lw::op insertImage data [list s $png] caption {s Dot} width {n 24}]
    check {[lsearch -exact [lmap m [lw::state doc4 annotations] {dict get $m kind}] image] >= 0} "insert image"
    set native2 [file join $dir structure.leanwrite]
    lw::savePath doc4 $native2
    lw::newDoc doc5
    lw::openPath doc5 $native2
    check {[lw::state doc5 annotations] eq [lw::state doc4 annotations] && [text doc5] eq [text doc4]} "structure survives the native format"
    check {[catch {lw::savePath doc4 $rtf}]} "RTF refuses documents with structure"
    # Recovery snapshot and mail merge
    set ::env(XDG_DATA_HOME) [file join $dir data]
    set ::env(LOCALAPPDATA) [file join $dir data]
    lw::writeRecovery doc2
    lw::call doc2 [lw::op replace first {n 0} last {n 0} text {s Y}]
    lw::writeRecovery doc2
    set copies [glob -nocomplain -directory [lw::recoveryDir] *.leanwrite]
    check {[llength $copies] == 1} "recovery snapshot written for unsaved changes"
    lw::newDoc doc6
    lw::call doc6 [lw::op recoverNative file [list r [lw::jsonLine [lw::readBounded [lindex $copies 0] 10000000 x]]]]
    check {[text doc6] eq [text doc2] && [lw::state doc6 dirty]} "recovered copy opens unsaved"
    lw::call doc6 [lw::op new]
    lw::call doc6 [lw::op replace first {n 0} last {n 0} text {s "Dear {{Name}},"}]
    lw::call doc6 [lw::op mailMerge records {r {[{"Name":"Ada"},{"Name":"Alan"}]}}]
    set files [lw_json_items [lw_json_raw $::lw::D(doc6,line) files]]
    check {[llength $files] == 2 && [string first Ada [lindex $files 0]] >= 0} "mail merge returns one native file per record"
    # JSON helpers
    check {[lw_json_parse {{"a":[1,"xé😀",true,null],"b":{}}}] eq [list a [list 1 "xé😀" 1 {}] b {}]} "JSON parser"
    check {[lw_json_quote "a\"b\\\n\u0001é"] eq "\"a\\\"b\\\\\\n\\u0001é\""} "JSON string quoting"
    foreach d {doc1 doc2 doc3 doc4 doc5 doc6} { lw::freeDoc $d }
}

# The same editor paths the keyboard and menus use, in real windows.
proc lw::test::gui {dir} {
    set ::lw::testing 1
    lw::guiInit
    set w [lw::newWindow]
    set t $w.text
    set real ::lw::tk$t
    update
    focus -force $t
    tk::TextInsert $t "Hello world"
    check {[text $w] eq "Hello world" && [$real get 1.0 end-1c] eq "Hello world"} "typing goes through Lean and is rendered"
    event generate $t <Key-Return>
    update
    tk::TextInsert $t "Second"
    check {[text $w] eq "Hello world\nSecond"} "Return inserts a paragraph break"
    $real tag add sel 1.0 1.5
    $real mark set insert 1.5
    lw::fmt $w bold
    set font [$real tag cget [lindex [$real tag names 1.0] 0] -font]
    check {[font actual $font -weight] eq "bold" && [lw::state $w dirty]} "bold renders with a bold font"
    $real tag remove sel 1.0 end
    $real mark set insert end-1c
    event generate $t <BackSpace>
    update
    check {[text $w] eq "Hello world\nSecon"} "BackSpace deletes through Lean"
    lw::undo $w
    check {[text $w] eq "Hello world\nSecond"} "undo"
    $real tag add sel 1.6 1.11
    $real mark set insert 1.11
    tk::TextInsert $t "Lean"
    check {[text $w] eq "Hello Lean\nSecond"} "typing over a selection is one replacement"
    lw::undo $w
    check {[text $w] eq "Hello world\nSecond"} "and one undo step"
    $real tag remove sel 1.0 end
    $real mark set insert 2.0
    lw::align $w center
    check {[$real tag cget [lindex [$real tag names 2.0] 0] -justify] eq "center"} "paragraph alignment renders"
    $real tag add sel 2.0 2.6
    set ::lw::D($w,ui,size) 18
    lw::changeSize $w
    set font [$real tag cget [lindex [$real tag names 2.0] 0] -font]
    check {[font actual $font -size] == 18} "font size from the toolbar"
    clipboard clear
    clipboard append "pasted "
    $real tag remove sel 1.0 end
    $real mark set insert 1.0
    lw::paste $w
    check {[string match "pasted Hello*" [text $w]]} "paste"
    lw::selectAll $w
    lw::copy $w
    check {[clipboard get] eq [text $w]} "copy exports the selection through Lean"
    lw::showFind $w
    set ::lw::D($w,find,query) Second
    lw::find $w 0
    check {[$real get sel.first sel.last] eq "Second"} "find selects and renders the match"
    destroy $w.find
    set native [file join $dir gui.leanwrite]
    lw::savePath $w $native
    check {![lw::state $w dirty] && [string match "gui.leanwrite*" [wm title $w]]} "save updates the title"
    set w2 [lw::newWindow]
    lw::destroyDoc $w2
    set w3 [lw::openFile $native]
    check {$w3 eq $w} "opening an open file shows its window"
    lw::destroyDoc $w
    set w4 [lw::openFile $native]
    check {[string match "pasted Hello*" [::lw::tk$w4.text get 1.0 end-1c]]} "reopened document renders"
    lw::call $w4 [lw::op select first {n 0} last {n 0}]
    lw::call $w4 [lw::op insertTable rows {n 2} columns {n 2}]
    set png iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR4nGP4z8DwHwAFAAH/iZk9HQAAAABJRU5ErkJggg==
    lw::call $w4 [lw::op insertImage data [list s $png] caption {s Dot} width {n 24}]
    check {[llength [::lw::tk$w4.text image names]] == 1} "images render inline"
    check {[lw::count ::lw::tk$w4.text end-1c] == [lw::state $w4 characters]} "widget positions match Lean's character positions"
    lw::destroyDoc $w4
}

proc lw::test::run {mode} {
    variable passed
    set dir [file join [expr {[info exists ::env(TEMP)] ? $::env(TEMP) : "/tmp"}] "leanwrite-selftest-[pid]"]
    file delete -force $dir
    file mkdir $dir
    set code [catch {
        if {$mode eq "gui"} { gui $dir } else { headless $dir }
    } message options]
    file delete -force $dir
    if {$code} {
        puts stderr "LeanWrite self-test failed: $message"
        puts stderr [dict get $options -errorinfo]
        flush stdout
        exit 1
    }
    puts "LeanWrite [expr {$mode eq "gui" ? "GUI " : ""}]self-test: $passed checks passed."
    flush stdout
    exit 0
}

# ---------------------------------------------------------------------------------
# Start

if {[lindex $argv 0] eq "--self-test"} {
    lw::test::run headless
} elseif {[lindex $argv 0] eq "--gui-self-test"} {
    lw::test::run gui
} else {
    lw::guiInit
    set icon [file join $::lw_resources leanwrite.png]
    if {[file exists $icon] && ![catch {image create photo -file $icon} source]} {
        image create photo lw::icon
        lw::icon copy $source -subsample 8 8
        image delete $source
    }
    catch {lw::offerRecovery}
    foreach path $argv {
        if {[string match -* $path]} continue
        lw::openFile $path
    }
    if {![llength $::lw::docs]} { lw::newWindow }
}
