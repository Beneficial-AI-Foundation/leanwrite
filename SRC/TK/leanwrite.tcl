# LeanWrite for Linux and Windows: the Tcl/Tk front end.
#
# The macOS app's front end is AppKit (SRC/NATIVE). On Linux and Windows this file plays
# the same role: it draws the window and menus, turns keystrokes and menu choices into
# requests to the Lean engine (leanwriteCore, one process per window, JSON lines on its
# standard input and output) and draws the snapshot the engine returns. Lean owns every
# document snapshot: text edits, formatting, lists, search, history, structure, review,
# fields, spelling, merge, preferences and the RTF, ODT and native file formats. Tk owns
# layout and drawing. README.txt lists what the macOS app can do and this one cannot.
#
# Started by launcher.c, which provides lw_tk_init, lw_json_parse, lw_json_raw,
# lw_json_items, lw_json_quote, lw_image_jpeg, lw_image_place and (Windows) lw_shell_open,
# and sets ::lw_resources.
#
#   LeanWrite [--] [FILE ...]   open the files (use -- before names starting with -)
#   LeanWrite --version         show the version
#   LeanWrite --help            show how to run LeanWrite (also -h)
#   LeanWrite --self-test       headless checks of the engine through this front end
#   LeanWrite --gui-self-test   the same through real windows (needs a display)

namespace eval lw {
    variable docs {}
    variable serial 0
    variable untitled 0
    variable windows [expr {$::tcl_platform(platform) eq "windows"}]
    variable gui 0
    variable testing 0
    variable recoveryEnabled 0
    # Self-tests put the answers to the next dialogs here.
    variable answers {}
    array set D {}
    # Text widget -> its document window.
    array set Doc {}
    # Preferences: the engine's own description of them, as JSON and as a dict.
    variable prefs {}
    variable prefsJson "{}"
    variable settingsChan ""
    # LeanWrite's own clipboard (text, RTF and structure of the last Copy or Cut).
    variable clip {}
    variable copiedStyle {}
    # File size limits, the same as the macOS app's.
    variable nativeLimit 1000000000
    variable rtfLimit 200000000
    variable otherLimit 10000000
    variable xmlNodeLimit 200000
    variable highlightNames {"No Highlight" Yellow Green Blue Pink Orange Purple Gray}
    variable highlightColors {"" #ffff00 #a8f0a8 #a8d8ff #ffb3d9 #ffd08a #d9b3ff #d9d9d9}
    variable papers {"US Letter" 612 792 A4 595 842 "US Legal" 612 1008 A5 420 595}
    variable paragraphStyles {Body Title "Heading 1" "Heading 2" "Heading 3" "Heading 4" "Heading 5" "Heading 6"}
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
# Preferences. Each engine holds its own copy. One more engine, which never receives a
# document, holds the copy that is saved: the settings file is the text it computes.

proc lw::settingsPath {} {
    if {$::lw::windows && [info exists ::env(APPDATA)]} {
        return [file join $::env(APPDATA) LeanWrite Preferences.json]
    }
    if {[info exists ::env(XDG_CONFIG_HOME)] && $::env(XDG_CONFIG_HOME) ne ""} {
        return [file join $::env(XDG_CONFIG_HOME) LeanWrite Preferences.json]
    }
    return [file join [file home] .config LeanWrite Preferences.json]
}

# The request that gives an engine these preferences (a JSON object's text).
proc lw::preferencesRequest {object} {
    set fields [string trim [string range [string trim $object] 1 end-1]]
    if {$fields eq ""} { return [lw::op preferences] }
    return "{\"op\":\"preferences\",$fields}"
}

proc lw::keepPreferences {reply line} {
    variable prefs [dict get $reply preferences]
    variable prefsJson [lw_json_raw $line preferences]
}

proc lw::loadSettings {} {
    variable settingsChan
    if {$settingsChan eq ""} { set settingsChan [lw::engineOpen] }
    set saved "{}"
    catch {
        set text [lw::jsonLine [lw::readBounded [lw::settingsPath] 1000000 settings]]
        if {[string match "\{*" [string trim $text]]} { set saved $text }
    }
    if {[catch {lw::engineCall $settingsChan [lw::preferencesRequest $saved]} result]} {
        # An unusable file: Lean's default preferences.
        set result [lw::engineCall $settingsChan [lw::op preferences]]
    }
    lw::keepPreferences {*}$result
}

# Change preferences here, in every open document and in the settings file.
proc lw::setPreferences {args} {
    variable settingsChan
    variable D
    lw::keepPreferences {*}[lw::engineCall $settingsChan [lw::op preferences {*}$args]]
    foreach w $::lw::docs {
        catch {lw::call $w [lw::op preferences {*}$args] 0}
        lw::preferencesChanged $w
    }
    catch {
        lassign [lw::engineCall $settingsChan [lw::op exportSettings]] reply line
        file mkdir [file dirname [lw::settingsPath]]
        lw::writeAtomic [lw::settingsPath] [encoding convertto utf-8 [dict get $reply settings]] 0
    }
    if {$::lw::gui} { lw::refreshPreferencesWindow }
}

proc lw::pref {key} { return [dict get $::lw::prefs $key] }
proc lw::privateMode {} { return [lw::pref privateMode] }
proc lw::togglePreference {key} {
    if {[catch {lw::setPreferences $key [list b [expr {![lw::pref $key]}]]} message options]} { lw::showError $message $options }
}

proc lw::recoveryAllowed {} {
    return [expr {$::lw::recoveryEnabled && ![lw::privateMode]}]
}

proc lw::setRecoveryEnabled {enabled} {
    set ::lw::recoveryEnabled $enabled
    if {![lw::recoveryAllowed]} {
        foreach w $::lw::docs { lw::dropRecovery $w }
    }
}

proc lw::preferencesChanged {w} {
    variable D
    if {![lw::recoveryAllowed]} { lw::dropRecovery $w }
    lw::sendWords $w
    if {$::lw::gui && [info exists D($w,built)]} { lw::render $w }
}

# The word list for the engine's spelling checker, sent once to each document's engine.
proc lw::sendWords {w} {
    variable D
    variable words
    if {$D($w,words) || ![lw::pref checkSpelling]} return
    if {![info exists words]} {
        set words ""
        catch {
            set f [open [file join $::lw_resources words.txt] r]
            fconfigure $f -encoding utf-8
            set words [read $f]
            close $f
        }
    }
    if {$words eq ""} return
    if {![catch {lw::call $w [lw::op configureDictionary words [list s $words]] 0}]} { set D($w,words) 1 }
}

# ---------------------------------------------------------------------------------
# Documents (window-independent part, also used by the headless self-test)

proc lw::newDoc {w} {
    variable D
    set D($w,chan) [lw::engineOpen]
    foreach {key value} {file "" stamp "" format native applying 0 signature "" recovery "" ins {} words 0
                         line "" reply {} zoom 1.0 count 0 comment 0 crlf 0} { set D($w,$key) $value }
    set D($w,images) {}
    lw::call $w [lw::preferencesRequest $::lw::prefsJson] 0
    lw::sendWords $w
    # After the preferences, so that it starts with the font and page chosen there.
    lw::call $w [lw::op new] 0
}

proc lw::freeDoc {w} {
    variable D
    lw::engineClose $D($w,chan)
    foreach {key image} $D($w,images) { catch {image delete $image} }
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

# A user's action: synchronizes the selection first, reports refusals in a dialog, and
# uses the tracked form of a formatting command while Track Changes is on.
proc lw::command {w json {render 1}} {
    variable D
    if {$::lw::gui} { lw::syncSelection $w }
    if {[lw::state $w tracking] && [lw::state $w first] != [lw::state $w last]} {
        foreach {plain tracked} {format formatTracked setStyle setStyleTracked resize resizeTracked} {
            set start "\{\"op\":\"$plain\""
            if {[string equal -length [string length $start] $start $json]} {
                set json "\{\"op\":\"$tracked\"[string range $json [string length $start] end]"
                break
            }
        }
    }
    if {[catch {
        set D($w,reply) [lw::call $w $json 0]
        lw::stampRevisions $w
        if {$render && $::lw::gui && [info exists D($w,built)]} { lw::render $w }
    } message options]} {
        lw::showError $message $options
        return 0
    }
    return 1
}

# The engine has no clock and no user name: new tracked changes get the time, and the name
# from the preferences (never in Private mode).
proc lw::stampRevisions {w} {
    foreach r [lw::state $w revisions] {
        if {[dict get $r date] eq ""} {
            set author [expr {[lw::privateMode] ? "" : [lw::pref author]}]
            lw::call $w [lw::op stampRevisions author [list s $author] date [list s [clock format [clock seconds] -format "%Y-%m-%d %H:%M"]]] 0
            return
        }
    }
}

proc lw::showError {message {options {}}} {
    if {$options ne "" && [dict exists $options -errorcode] && [dict get $options -errorcode] ni {LEANWRITE NONE}} {
        catch {append message "\n\n" [dict get $options -errorinfo]}
    }
    if {$::lw::testing || !$::lw::gui} { error $message }
    tk_messageBox -icon warning -title LeanWrite -message "LeanWrite could not complete that action" -detail $message
}

proc lw::nextAnswer {} {
    variable answers
    if {![llength $answers]} { error "a dialog opened that the self-test did not expect" }
    set answers [lassign $answers answer]
    return $answer
}

# 1 when the user agrees.
proc lw::confirm {message detail} {
    if {$::lw::testing || !$::lw::gui} { return [lw::nextAnswer] }
    return [expr {[tk_messageBox -icon question -type okcancel -title LeanWrite -message $message -detail $detail] eq "ok"}]
}

# Escape and the window's close button choose button $i of the tk_dialog $d.
proc lw::cancelWith {d i} {
    if {![winfo exists $d.button$i]} return
    bind $d <Escape> [list $d.button$i invoke]
    wm protocol $d WM_DELETE_WINDOW [list $d.button$i invoke]
}

# The file on disk is not the one this window read or wrote. Returns saveas, overwrite or
# cancel; the first button, and the default, is the safe one, as in the macOS app.
proc lw::changedOnDiskChoice {w path} {
    if {$::lw::testing || !$::lw::gui} { return [lw::nextAnswer] }
    set parent [expr {[winfo exists $w] ? $w : "."}]
    set dialog [expr {$parent eq "." ? ".changed" : "$parent.changed"}]
    # tk_dialog ignores Escape and the window's close button: make both mean Cancel.
    after idle [list lw::cancelWith $dialog 2]
    set choice [tk_dialog $dialog LeanWrite "Overwrite “[file tail $path]”?\n\nThis file has changed outside LeanWrite since it was opened or saved here. Saving replaces those changes. Choosing a new filename is safer." warning 0 "Save As…" Overwrite Cancel]
    return [lindex {saveas overwrite cancel} [expr {$choice < 0 ? 2 : $choice}]]
}

proc lw::readOnlyChoice {w path} {
    if {$::lw::testing || !$::lw::gui} { return [lw::nextAnswer] }
    set dialog $w.readonly
    after idle [list lw::cancelWith $dialog 1]
    set choice [tk_dialog $dialog LeanWrite "“[file tail $path]” is read-only." warning 0 "Save As…" Cancel]
    return [expr {$choice == 0 ? "saveas" : "cancel"}]
}

# ---------------------------------------------------------------------------------
# Files

proc lw::extension {path} { return [string tolower [string trimleft [file extension $path] .]] }
proc lw::isNative {ext} { return [expr {$ext in {leanwrite leanword lword}}] }

proc lw::sizeText {limit} {
    return [expr {$limit >= 1000000000 ? "[expr {$limit / 1000000000}] GB" : "[expr {$limit / 1000000}] MB"}]
}

proc lw::readBounded {path limit what} {
    if {![file exists $path]} { error "“[file tail $path]” was not found." }
    if {![file isfile $path]} { error "Expected a single document file." }
    set refusal "LeanWrite opens $what files up to [lw::sizeText $limit]."
    if {[file size $path] > $limit} { error $refusal }
    set f [open $path rb]
    try { set data [read $f [expr {$limit + 1}]] } finally { close $f }
    if {[string length $data] > $limit} { error $refusal }
    return $data
}

# Write bytes beside the target, keep a .bak of the previous file, then replace it.
proc lw::writeAtomic {path bytes {backup 1} {permissions ""}} {
    if {!$::lw::windows && $permissions eq "" && [file exists $path]} {
        set permissions [file attributes $path -permissions]
    }
    if {$backup && [file exists $path]} {
        # The file may have become read-only while a dialog was open.
        if {![file writable $path]} { error "“[file tail $path]” is read-only." }
        if {[file size $path] > $::lw::nativeLimit} { error "Refusing to overwrite a file larger than 1 GB." }
        lw::writeAtomic $path.bak [lw::readBounded $path $::lw::nativeLimit backup] 0 $permissions
    }
    set temp "$path.lw[pid][incr ::lw::serial].tmp"
    # A new file gets the usual permissions. A copy of an existing file stays private until
    # it has that file's own permissions, so that a private document is never readable.
    if {$::lw::windows || $permissions eq ""} {
        set f [open $temp wb]
    } else {
        set f [open $temp {WRONLY CREAT EXCL BINARY} 0o600]
    }
    try {
        puts -nonewline $f $bytes
        close $f
        # If the file system refuses, the copy stays private.
        if {$permissions ne ""} { catch {file attributes $temp -permissions $permissions} }
        file rename -force $temp $path
    } on error {message options} {
        catch {close $f}
        catch {file delete $temp}
        return -options $options $message
    }
}

proc lw::stamp {path} {
    if {[catch {list [file mtime $path] [file size $path]} stamp]} { return "" }
    return $stamp
}

# The file a path leads to, links followed, so that saving replaces the file and not the link.
proc lw::realPath {path} {
    return [file dirname [file normalize [file join [file normalize $path] x]]]
}

# JSON text from disk as one protocol line (JSON strings cannot hold raw newlines).
proc lw::jsonLine {bytes} {
    set text [encoding convertfrom -profile replace utf-8 $bytes]
    if {[catch {lw_json_parse $text}]} { error "Invalid LeanWrite document." }
    return [string map [list \r\n " " \n " " \r " "] $text]
}

proc lw::utf8 {bytes what} {
    if {[catch {encoding convertfrom -profile strict utf-8 $bytes} text]} { error "$what must use UTF-8 encoding." }
    return $text
}

proc lw::openPath {w path} {
    variable D
    set path [lw::realPath $path]
    set ext [lw::extension $path]
    set crlf 0
    if {[lw::isNative $ext]} {
        set file [lw::jsonLine [lw::readBounded $path $::lw::nativeLimit LeanWrite]]
        lw::call $w [lw::op openNative file [list r $file]]
        set format native
    } elseif {$ext eq "rtf"} {
        set rtf [encoding convertfrom iso8859-1 [lw::readBounded $path $::lw::rtfLimit RTF]]
        if {[catch {lw::call $w [lw::op open rtf [list s $rtf]]} message options]} {
            if {[string match Unsupported* $message]} {
                error "$message\n\nOn Linux and Windows LeanWrite opens the RTF that LeanWrite writes, not RTF written by other programs."
            }
            return -options $options $message
        }
        set format rtf
    } elseif {$ext eq "txt"} {
        set text [lw::utf8 [lw::readBounded $path $::lw::otherLimit text] "Text files"]
        # Keep CRLF when the file has at least one and no lone LF.
        set crlf [expr {[string first "\r\n" $text] >= 0 && ![regexp {(^|[^\r])\n} $text]}]
        lw::call $w [lw::op openInterchange runs [list r "\[[lw::obj text [list s $text] style {r {{}}}]\]"]]
        set format txt
    } elseif {$ext eq "odt"} {
        lw::call $w [lw::op openODT xml [list r [lw::readOdt $path]]]
        set format odt
    } elseif {$ext eq "docx"} {
        set runs [lw::readDocx $path]
        if {$::lw::gui && !$::lw::testing} {
            tk_messageBox -icon info -title "Word import" -message "LeanWrite imports the text and basic direct formatting." \
                -detail "Named styles, page layout and review metadata are outside this import. Keep the original Word file."
        }
        lw::call $w [lw::op openInterchange runs [list r $runs]]
        set format docx
    } else {
        error "On Linux and Windows LeanWrite opens .leanwrite, .rtf, .odt, .txt and .docx files, not [expr {$ext eq "" ? "files without an extension" : ".$ext files"}]."
    }
    set D($w,crlf) $crlf
    set D($w,format) $format
    set D($w,file) $path
    set D($w,stamp) [lw::stamp $path]
    lw::noteRecent $path
    if {$::lw::gui} { lw::updateStatus $w }
}

proc lw::hasStructure {w} {
    set page [lw::state $w page]
    if {[llength [lw::state $w annotations]] || [llength [lw::state $w styles]] || [llength [lw::state $w revisions]]
        || [lw::state $w tracking] || [dict get $page header] ne "" || [dict get $page footer] ne ""
        || [dict get $page tabs] ne "" || ![dict get $page numbers]} { return 1 }
    foreach {key value} {width 612 height 792 left 72 right 72 top 72 bottom 72} {
        if {[dict get $page $key] != $value} { return 1 }
    }
    return 0
}

proc lw::isRich {w} {
    foreach run [lw::state $w runs] {
        set s [dict get $run style]
        foreach {key value} {bold 0 italic 0 underline 0 strike 0 position 0 highlight 0 font Helvetica size 24 color auto
                             alignment left indent 0 firstIndent 0 rightIndent 0 spaceBefore 0 spaceAfter 0 lineSpacing 240 lineMultiple 1 list 0 colorSpace srgb} {
            if {[dict get $s $key] ne $value} { return 1 }
        }
    }
    return 0
}

# Save to $path in the format its extension names. Returns 0 on Cancel, and returns 1 only if
# the current document was saved; a converted copy does not make it safe to close.
proc lw::savePath {w path {saveAs 0}} {
    variable D
    set path [lw::realPath $path]
    if {[file exists $path] && ![file writable $path]} {
        if {$saveAs || $D($w,file) ne $path} { error "“[file tail $path]” is read-only." }
        if {[lw::readOnlyChoice $w $path] eq "saveas"} { return [lw::saveAs $w] }
        return 0
    }
    foreach other $::lw::docs {
        if {$other ne $w && $D($other,file) eq $path} {
            error "That file is already open in another LeanWrite window. Choose a different filename."
        }
    }
    set observed [lw::stamp $path]
    if {$D($w,file) eq $path && $observed ne "" && $observed ne $D($w,stamp)} {
        switch [lw::changedOnDiskChoice $w $path] {
            overwrite {}
            saveas { return [lw::saveAs $w] }
            default { return 0 }
        }
    }
    set ext [lw::extension $path]
    set copy 0
    if {[lw::isNative $ext]} {
        lw::call $w [lw::op exportNative] 0
        set bytes [encoding convertto utf-8 [lw_json_raw $D($w,line) file]]
        if {[string length $bytes] > $::lw::nativeLimit} { error "LeanWrite documents are limited to 1 GB." }
        set format native
    } elseif {$ext eq "rtf"} {
        set bytes [dict get [lw::call $w [lw::op export] 0] rtf]
        if {![string is ascii $bytes]} { error "The Lean RTF writer returned invalid non-ASCII output." }
        if {[string length $bytes] > $::lw::rtfLimit} { error "This document's RTF exceeds the limit of 200 MB. Shorten it before saving." }
        set format rtf
    } elseif {$ext eq "odt"} {
        set content [dict get [lw::call $w [lw::op exportODT] 0] content]
        set bytes [lw::odtPackage $content]
        if {[string length $bytes] > $::lw::otherLimit} { error "ODT exceeds 10 MB." }
        set reader [lw::engineOpen]
        try {
            lassign [lw::engineCall $reader [lw::op openODT xml [list r [lw::xmlJson $content]]]] reopened
        } finally {
            lw::engineClose $reader
        }
        if {[dict get $reopened runs] ne [lw::state $w runs]} {
            if {![lw::confirm "Export an OpenDocument copy?" \
                "This file reopens with different text or formatting. Use .leanwrite to save the complete document."]} { return 0 }
            set copy 1
        }
        set format odt
    } elseif {$ext eq "docx"} {
        if {![lw::confirm "Export a Word copy?" \
            "The .docx copy contains text and basic character formatting. To save the complete document, choose .leanwrite."]} { return 0 }
        set bytes [lw::docxPackage [lw::state $w runs]]
        if {[string length $bytes] > $::lw::otherLimit} { error "DOCX exceeds 10 MB." }
        set copy 1
    } elseif {$ext eq "txt"} {
        set copy [expr {[lw::hasStructure $w] || [lw::isRich $w]}]
        if {$copy && ![lw::confirm "Save a converted copy?" \
            "Plain text keeps only the characters. Formatting, lists, document structure, review information and page settings are not saved. Use the native .leanwrite format to keep all LeanWrite features."]} {
            error "Conversion cancelled; use .leanwrite to preserve the complete document."
        }
        set text [lw::documentText $w]
        if {$D($w,crlf)} { set text [string map [list \n \r\n] $text] }
        set bytes [encoding convertto utf-8 $text]
        set format txt
    } else {
        error "Choose .leanwrite, .odt, .rtf, .txt or .docx."
    }
    if {[lw::stamp $path] ne $observed} {
        error "The destination changed while confirming the save. Review it and try again."
    }
    lw::writeAtomic $path $bytes
    if {$copy} {
        # A converted copy does not replace the current document or its recovery snapshot.
        if {$D($w,file) eq $path} { set D($w,stamp) [lw::stamp $path] }
        lw::noteRecent $path
        return 0
    }
    lw::dropRecovery $w
    lw::call $w [lw::op saved] 0
    set D($w,file) $path
    set D($w,format) $format
    set D($w,stamp) [lw::stamp $path]
    lw::noteRecent $path
    if {$::lw::gui} { lw::updateStatus $w }
    return 1
}

# Open Recent. The engine keeps at most ten paths, and none while Private mode is on.
proc lw::stringArray {items} { return "\[[join [lmap item $items {lw_json_quote $item}] ,]\]" }
proc lw::noteRecent {path} {
    if {[lw::privateMode]} return
    set paths [list $path]
    foreach p [lw::pref recentFiles] { if {$p ne $path} { lappend paths $p } }
    if {$paths eq [lw::pref recentFiles]} return
    catch {lw::setPreferences recentFiles [list r [lw::stringArray $paths]]}
}

# ---------------------------------------------------------------------------------
# OpenDocument text. The contents are written and read by the Lean ODT codec, which covers
# text and character formatting only and refuses everything else; the ZIP package and the
# XML syntax are handled here.

proc lw::zipStore {files} {
    set body ""
    set central ""
    set count 0
    foreach {name data} $files {
        set name [encoding convertto utf-8 $name]
        set offset [string length $body]
        set fields [binary format ssssiiiss 0 0 0 33 [zlib crc32 $data] [string length $data] [string length $data] [string length $name] 0]
        append body [binary format is 0x04034b50 20] $fields $name $data
        append central [binary format iss 0x02014b50 20 20] $fields [binary format sssii 0 0 0 0 $offset] $name
        incr count
    }
    return $body$central[binary format issssiis 0x06054b50 0 0 $count $count [string length $central] [string length $body] 0]
}

proc lw::unzip {data} {
    set bad "Invalid, encrypted, oversized, or unsupported Office ZIP package."
    set size [string length $data]
    set end [string last PK\x05\x06 $data]
    if {$end < 0 || $size - $end < 22} { error $bad }
    binary scan $data @${end}issssiuiusu signature disk start here count length position comment
    if {$disk || $start || $here != $count || $count > 128 || $position + $length > $end || $end + 22 + $comment != $size} { error $bad }
    set files {}
    set total 0
    for {set i 0} {$i < $count} {incr i} {
        if {$position + 46 > $end} { error $bad }
        binary scan $data @${position}iususususususuiuiuiusususususuiuiu signature by need flags method time date crc packed plain nameLength extra note disk internal external local
        set name [encoding convertfrom -profile replace utf-8 [string range $data $position+46 [expr {$position + 45 + $nameLength}]]]
        incr total $plain
        if {$signature != 0x02014b50 || ($flags & 1) || $method ni {0 8} || $total > $::lw::otherLimit || $local + 30 > $size
            || [dict exists $files $name] || [string match /* $name] || ".." in [split $name /]} { error $bad }
        binary scan $data @${local}iux22susu signature localName localExtra
        set at [expr {$local + 30 + $localName + $localExtra}]
        if {$signature != 0x04034b50 || $at + $packed > $size} { error $bad }
        set value [string range $data $at [expr {$at + $packed - 1}]]
        if {$method == 8} {
            set stream [zlib stream inflate]
            try {
                $stream put $value
                # One byte more than promised is enough to see that the size is wrong.
                set value [$stream get [expr {$plain + 1}]]
            } on error {} { error $bad } finally { $stream close }
        }
        if {[string length $value] != $plain || ([zlib crc32 $value] & 0xffffffff) != $crc} { error $bad }
        dict set files $name $value
        incr position [expr {46 + $nameLength + $extra + $note}]
    }
    return $files
}

proc lw::odtPackage {content} {
    set type application/vnd.oasis.opendocument.text
    set manifest "<?xml version=\"1.0\" encoding=\"UTF-8\"?><manifest:manifest xmlns:manifest=\"urn:oasis:names:tc:opendocument:xmlns:manifest:1.0\" manifest:version=\"1.3\"><manifest:file-entry manifest:full-path=\"/\" manifest:media-type=\"$type\" manifest:version=\"1.3\"/><manifest:file-entry manifest:full-path=\"content.xml\" manifest:media-type=\"text/xml\"/></manifest:manifest>"
    return [lw::zipStore [list mimetype $type content.xml [encoding convertto utf-8 $content] META-INF/manifest.xml $manifest]]
}

proc lw::readOdt {path} {
    set files [lw::unzip [lw::readBounded $path $::lw::otherLimit ODT]]
    foreach name {mimetype content.xml META-INF/manifest.xml} {
        if {![dict exists $files $name]} { error "ODT package is missing a required entry." }
    }
    if {[dict get $files mimetype] ne "application/vnd.oasis.opendocument.text"} { error "Not an OpenDocument text package." }
    foreach name [dict keys $files] {
        # Refuse other styles, pictures and settings rather than silently drop them.
        if {$name ni {mimetype content.xml META-INF/manifest.xml meta.xml}} {
            error "On Linux and Windows LeanWrite opens the ODT files that LeanWrite writes. This one has parts it cannot keep ($name), so it was written by another program."
        }
    }
    return [lw::xmlJson [lw::utf8 [dict get $files content.xml] "ODT XML"]]
}

proc lw::xmlText {text} {
    if {[string first & $text] < 0} { return $text }
    set out ""
    set at 0
    while {[set amp [string first & $text $at]] >= 0} {
        append out [string range $text $at $amp-1]
        set semi [string first ";" $text $amp]
        set name [string range $text $amp+1 $semi-1]
        set known {amp & lt < gt > quot \" apos '}
        if {[dict exists $known $name]} {
            append out [dict get $known $name]
        } elseif {[regexp {^#(?:x([0-9A-Fa-f]{1,6})|([0-9]{1,7}))$} $name -> hex decimal]} {
            append out [format %c [expr {$hex ne "" ? "0x$hex" : [scan $decimal %d]}]]
        } else { error "ODT XML contains an unknown entity." }
        set at [expr {$semi + 1}]
    }
    return $out[string range $text $at end]
}

# An XML document as the JSON tree the Lean ODT reader takes: each element is
# {"tag":…,"attrs":{…},"children":[…]}, text is a string, names carry the usual prefixes.
proc lw::xmlJson {xml {kind ODT}} {
    set known {urn:oasis:names:tc:opendocument:xmlns:office:1.0 office urn:oasis:names:tc:opendocument:xmlns:text:1.0 text
               urn:oasis:names:tc:opendocument:xmlns:style:1.0 style urn:oasis:names:tc:opendocument:xmlns:xsl-fo-compatible:1.0 fo
               http://schemas.openxmlformats.org/wordprocessingml/2006/main w
               http://purl.oclc.org/ooxml/wordprocessingml/main w}
    if {[regexp -nocase {<!(DOCTYPE|ENTITY)} $xml]} { error "$kind XML must be UTF-8 without DTDs or entity declarations." }
    set xml [string map [list \r\n \n \r \n] $xml]
    set bad "$kind document XML is not well formed."
    set at [expr {[string index $xml 0] eq "﻿" ? 1 : 0}]
    set end [string length $xml]
    set depth 0
    set nodes 0
    set kids(0) {}
    set space(0) {xml http://www.w3.org/XML/1998/namespace}
    set name(0) ""
    set opened(0) ""
    while {$at < $end} {
        if {[string index $xml $at] ne "<"} {
            set next [string first < $xml $at]
            if {$next < 0} { set next $end }
            set text [lw::xmlText [string range $xml $at $next-1]]
            set at $next
            if {$name($depth) ni {text:p text:span w:t} && [string trim $text] eq ""} continue
            if {!$depth} { error $bad }
            lappend kids($depth) [lw_json_quote $text]
            incr nodes
        } elseif {[string range $xml $at $at+1] eq "<?"} {
            set at [string first ?> $xml $at]
            if {$at < 0} { error $bad }
            incr at 2
        } elseif {[string range $xml $at $at+3] eq "<!--"} {
            set at [string first --> $xml $at]
            if {$at < 0} { error $bad }
            incr at 3
        } elseif {[regexp -start $at {\A</([^\s>]+)\s*>} $xml match closing]} {
            if {!$depth || $closing ne $opened($depth)} { error $bad }
            set node "[string range $head($depth) 0 end],\"children\":\[[join $kids($depth) ,]\]\}"
            incr depth -1
            lappend kids($depth) $node
            incr at [string length $match]
        } elseif {[regexp -start $at {\A<([^\s/>=<]+)((?:\s+[^\s=/>]+\s*=\s*(?:"[^"<]*"|'[^'<]*'))*)\s*(/?)>} $xml match tag attributes empty]} {
            if {!$depth && [llength $kids(0)]} { error $bad }
            if {$depth >= 64 || [incr nodes] > $::lw::xmlNodeLimit} { error "$kind XML exceeds nesting or node limits." }
            incr at [string length $match]
            incr depth
            set spaces $space([expr {$depth - 1}])
            set plain {}
            foreach {all key double single} [regexp -all -inline {([^\s=]+)\s*=\s*(?:"([^"]*)"|'([^']*)')} $attributes] {
                set value [lw::xmlText $double$single]
                if {$key eq "xmlns"} { dict set spaces "" $value
                } elseif {[string match xmlns:* $key]} { dict set spaces [string range $key 6 end] $value
                } else { lappend plain $key $value }
            }
            set space($depth) $spaces
            set names {}
            foreach {raw attribute} [list $tag 0 {*}[concat {*}[lmap {key value} $plain {list $key 1}]]] {
                set colon [string first : $raw]
                set prefix [string range $raw 0 $colon-1]
                set uri ""
                if {$colon >= 0 || !$attribute} {
                    if {[dict exists $spaces $prefix]} { set uri [dict get $spaces $prefix] } elseif {$prefix ne ""} { error $bad }
                }
                set local [string range $raw $colon+1 end]
                lappend names [expr {[dict exists $known $uri] ? "[dict get $known $uri]:$local" : "{$uri}$local"}]
            }
            set members {}
            foreach key [lrange $names 1 end] {raw value} $plain { lappend members $key [list s $value] }
            set name($depth) [lindex $names 0]
            set opened($depth) $tag
            set kids($depth) {}
            set head($depth) "\{\"tag\":[lw_json_quote $name($depth)],\"attrs\":[lw::obj {*}$members]"
            if {$empty ne ""} {
                set node "$head($depth),\"children\":\[\]\}"
                incr depth -1
                lappend kids($depth) $node
            }
        } else { error $bad }
    }
    if {$depth || [llength $kids(0)] != 1} { error $bad }
    return [lindex $kids(0) 0]
}

# WordprocessingML body text and direct character formatting. No relationships
# are followed. Reject body elements that would otherwise lose text or objects.
proc lw::readDocx {path} {
    set files [lw::unzip [lw::readBounded $path $::lw::otherLimit DOCX]]
    if {![dict exists $files word/document.xml] || ![dict exists $files {[Content_Types].xml}]} {
        error "DOCX package is missing its main document or content types."
    }
    set root [lw_json_parse [lw::xmlJson [lw::utf8 [dict get $files word/document.xml] "DOCX XML"] DOCX]]
    if {[dict get $root tag] ne "w:document"} { error "The DOCX has no Word document." }
    set body {}
    foreach child [dict get $root children] {
        if {[dict get $child tag] eq "w:body"} { lappend body $child }
    }
    if {[llength $body] != 1} { error "The DOCX must contain one document body." }
    set paragraphs {}
    foreach paragraph [dict get [lindex $body 0] children] {
        switch [dict get $paragraph tag] {
            w:p { lappend paragraphs [lw::docxParagraph $paragraph] }
            w:sectPr {}
            default { error "This Word file has body content LeanWrite cannot import. Try a copy with only paragraphs and text." }
        }
    }
    set newline [lw::obj text [list s "\n"] style {r {{}}}]
    set runs {}
    set separator {}
    foreach paragraph $paragraphs {
        lappend runs {*}$separator {*}$paragraph
        set separator [list $newline]
    }
    return "\[[join $runs ,]\]"
}

proc lw::docxParagraph {paragraph} {
    set runs {}
    foreach run [dict get $paragraph children] {
        switch [dict get $run tag] {
            w:pPr - w:proofErr - w:bookmarkStart - w:bookmarkEnd - w:commentRangeStart - w:commentRangeEnd { continue }
            w:hyperlink { lappend runs {*}[lw::docxParagraph $run]; continue }
            w:r {}
            default { error "This Word file has paragraph content LeanWrite cannot import." }
        }
        set text ""
        set style {}
        foreach item [dict get $run children] {
            switch [dict get $item tag] {
                w:t { append text [join [dict get $item children] ""] }
                w:tab { append text "\t" }
                w:br - w:cr { append text "\n" }
                w:rPr { set style [lw::docxStyle [dict get $item children]] }
                w:commentReference - w:lastRenderedPageBreak {}
                default { error "This Word file has run content LeanWrite cannot import." }
            }
        }
        if {$text ne ""} { lappend runs [lw::obj text [list s $text] style [list r [lw::obj {*}$style]]] }
    }
    return $runs
}

proc lw::docxStyle {properties} {
    set style {}
    foreach property $properties {
        set attrs [dict get $property attrs]
        set val [expr {[dict exists $attrs w:val] ? [dict get $attrs w:val] : ""}]
        switch [dict get $property tag] {
            w:b - w:i - w:strike - w:u {
                set key [dict get {w:b bold w:i italic w:strike strike w:u underline} [dict get $property tag]]
                lappend style $key [list b [expr {$val ni {0 false off none}}]]
            }
            w:sz {
                if {[string is integer -strict $val] && $val >= 2 && $val <= 400} {
                    lappend style size [list n [expr {int($val)}]]
                }
            }
            w:rFonts {
                if {[dict exists $attrs w:ascii] && [dict get $attrs w:ascii] ne ""} {
                    lappend style font [list s [dict get $attrs w:ascii]]
                }
            }
            w:color {
                if {[regexp {^[0-9a-fA-F]{6}$} $val]} { lappend style color [list s #[string tolower $val]] }
            }
        }
    }
    return $style
}

proc lw::docxEscape {s} {
    return [string map {& &amp; < &lt; > &gt; \" &quot;} $s]
}

proc lw::docxPackage {runs} {
    set main http://schemas.openxmlformats.org/wordprocessingml/2006/main
    set doc "<?xml version=\"1.0\" encoding=\"UTF-8\"?><w:document xmlns:w=\"$main\"><w:body><w:p>"
    foreach run $runs {
        set style [dict get $run style]
        set props ""
        foreach {key tag} {bold b italic i strike strike} {
            if {[dict get $style $key]} { append props "<w:$tag/>" }
        }
        if {[dict get $style underline]} { append props {<w:u w:val="single"/>} }
        set font [lw::docxEscape [dict get $style font]]
        set size [dict get $style size]
        append props "<w:rFonts w:ascii=\"$font\" w:hAnsi=\"$font\"/><w:sz w:val=\"$size\"/>"
        set color [dict get $style color]
        if {$color ne "auto"} { append props "<w:color w:val=\"[string range $color 1 end]\"/>" }

        set separator ""
        foreach line [split [dict get $run text] "\n"] {
            append doc $separator
            set separator "</w:p><w:p>"
            if {[string length $doc] > $::lw::otherLimit} { error "DOCX exceeds 10 MB." }
            if {[regexp {[\x00-\x08\x0b-\x1f\ufffe\uffff]} $line]} {
                error "Word export cannot represent a control character in this document. Use .leanwrite."
            }
            if {$line eq ""} continue
            set text [string map [list "\t" {</w:t><w:tab/><w:t xml:space="preserve">}] [lw::docxEscape $line]]
            append doc "<w:r><w:rPr>$props</w:rPr><w:t xml:space=\"preserve\">$text</w:t></w:r>"
            if {[string length $doc] > $::lw::otherLimit} { error "DOCX exceeds 10 MB." }
        }
    }
    append doc "</w:p></w:body></w:document>"
    if {[regexp -all {<[^/?]} $doc] + [regexp -all {<w:t [^>]*>[^<]} $doc] > $::lw::xmlNodeLimit} {
        error "DOCX exceeds the XML node limit. Use .leanwrite or split the document."
    }
    set types {<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types"><Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/><Override PartName="/word/document.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.document.main+xml"/></Types>}
    set relationships {<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships"><Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="word/document.xml"/></Relationships>}
    return [lw::zipStore [list {[Content_Types].xml} $types _rels/.rels $relationships word/document.xml [encoding convertto utf-8 $doc]]]
}

# ---------------------------------------------------------------------------------
# Recovery snapshots (every ten seconds while a window has unsaved changes; the engine
# refuses them while Private mode is on)

proc lw::recoveryDir {} {
    if {$::lw::windows && [info exists ::env(LOCALAPPDATA)]} {
        return [file join $::env(LOCALAPPDATA) LeanWrite Recovery]
    }
    if {[info exists ::env(XDG_DATA_HOME)] && $::env(XDG_DATA_HOME) ne ""} {
        return [file join $::env(XDG_DATA_HOME) LeanWrite Recovery]
    }
    return [file join [file home] .local share LeanWrite Recovery]
}

proc lw::recoveryName {} {
    return [file join [lw::recoveryDir] "[clock milliseconds]-[pid]-[incr ::lw::serial].leanwrite"]
}

# The copies left behind: not those of another LeanWrite that is still running.
proc lw::orphanedCopies {} {
    return [lmap path [lsort [glob -nocomplain -types f -directory [lw::recoveryDir] *.leanwrite]] {
        if {[regexp {^\d+-(\d{1,9})-\d+$} [file rootname [file tail $path]] all pid] && [lw_running $pid]} continue
        set path
    }]
}

proc lw::writeRecovery {w} {
    variable D
    if {![info exists D($w,chan)]} return
    after 10000 [list lw::writeRecovery $w]
    if {![lw::recoveryAllowed] || ![lw::state $w dirty]} { lw::dropRecovery $w; return }
    if {[catch {
        if {$D($w,recovery) eq ""} {
            file mkdir [lw::recoveryDir]
            set D($w,recovery) [lw::recoveryName]
        }
        lassign [lw::engineCall $D($w,chan) [lw::op exportRecovery]] reply line
        lw::writeAtomic $D($w,recovery) [encoding convertto utf-8 [lw_json_raw $line file]] 0
        if {!$::lw::windows} { file attributes $D($w,recovery) -permissions 0600 }
    } message]} {
        catch {$w.status configure -text "Recovery copy failed: $message"}
    }
}

proc lw::dropRecovery {w} {
    variable D
    if {$D($w,recovery) ne ""} { catch {file delete $D($w,recovery)} }
}

# ---------------------------------------------------------------------------------
# Copy and paste, the part without a window.
# Copy asks the engine for the selection with its structure. In Private mode the engine
# answers only a copy that stays inside LeanWrite.

proc lw::copySelection {w} {
    variable clip
    set reply [lw::call $w [lw::op exportStructured system [list b [expr {![lw::privateMode]}]]] 0]
    set clip [dict create text [dict get $reply text] rtf [dict get $reply rtf] marks [lw_json_raw $::lw::D($w,line) marks]]
}

proc lw::pasteRequest {a b plain} {
    variable clip
    set range [list first [list n $a] last [list n $b]]
    if {$plain} { return [lw::op replace {*}$range text [list s [dict get $clip text]]] }
    if {[dict get $clip marks] ne "\[\]"} {
        return [lw::op pasteStructured {*}$range rtf [list s [dict get $clip rtf]] marks [list r [dict get $clip marks]]]
    }
    return [lw::op pasteRtf {*}$range rtf [list s [dict get $clip rtf]]]
}

# Text from another program: one kind of line end, and no control characters.
proc lw::cleanText {text} {
    return [regsub -all {[\u0000-\u0008\u000b\u000e-\u001f\u007f]} [string map [list \r\n \n \r \n \v \n   \n   \n] $text] ""]
}

proc lw::words {text} { return [regexp -all {[^\s ]+} $text] }
proc lw::paragraphs {text} {
    set n 0
    foreach part [split $text \n\f] { if {$part ne ""} { incr n } }
    return $n
}

# ---------------------------------------------------------------------------------
# Drawing the snapshot into a Tk text widget
#
# Every character of the document is one index of the widget, and an image is one index
# too. List bullets and numbers are not part of the document: the engine says where they
# go. They are inserted into the widget as extra characters, like the cell numbers shown
# beside table cells, and D($w,ins) lists them as {position length} pairs. lw::idx and
# lw::count translate between the engine's positions and the widget's.

proc lw::idx {w n} {
    variable D
    set shift 0
    foreach pair $D($w,ins) {
        lassign $pair at length
        if {$at > $n} break
        incr shift $length
    }
    return "1.0 + [expr {$n + $shift}] indices"
}

proc lw::count {w index} {
    variable D
    set n [::lw::tk$w.text count -indices 1.0 $index]
    if {$n eq ""} { set n 0 }
    set shift 0
    foreach pair $D($w,ins) {
        lassign $pair at length
        if {$n <= $at + $shift} break
        if {$n < $at + $shift + $length} { return $at }
        incr shift $length
    }
    return [expr {$n - $shift}]
}

proc lw::zoom {w} { variable D; return $D($w,zoom) }
proc lw::points {w twips} { return [format %.2fp [expr {$twips / 20.0 * [lw::zoom $w]}]] }
proc lw::pixels {w points} { return [expr {[winfo fpixels $w.text 1p] * $points * [lw::zoom $w]}] }

# The tag (and font) for one engine Style, created on first use in this widget.
proc lw::styleTag {w style} {
    variable D
    variable Fonts
    set key {}
    foreach k {font size bold italic underline strike position highlight color alignment indent firstIndent rightIndent
               lineSpacing lineMultiple spaceBefore spaceAfter} { lappend key [dict get $style $k] }
    if {[info exists D($w,tag,$key)]} { return $D($w,tag,$key) }
    lassign $key family size bold italic underline strike position highlight color alignment indent first right spacing multiple before after
    set zoom [lw::zoom $w]
    set points [expr {$size / 2.0}]
    # Superscript and subscript are drawn smaller and shifted, as in the macOS app.
    set shown [expr {max(1.0, $points * ($position ? 0.7 : 1.0) * $zoom)}]
    set fontKey [list $family $shown $bold $italic $underline $strike]
    if {![info exists Fonts($fontKey)]} {
        # Tk takes whole points or, as a negative number, whole pixels.
        set Fonts($fontKey) [font create -family $family -size [expr {$shown == int($shown) ? int($shown) : -max(1, round([winfo fpixels $w.text ${shown}p]))}] \
            -weight [expr {$bold ? "bold" : "normal"}] -slant [expr {$italic ? "italic" : "roman"}] \
            -underline [expr {$underline ? 1 : 0}] -overstrike [expr {$strike ? 1 : 0}]]
    }
    set tag "style[incr D($w,tags)]"
    set D($w,tag,$key) $tag
    set real ::lw::tk$w.text
    # Line spacing: a multiple of single spacing or an "at least" height, both as extra space
    # above every display line (Tk has no line-height setting).
    set single [expr {$points * 1.2}]
    if {$multiple} {
        set extra [expr {max(0.0, ($spacing / 240.0 - 1.0) * $single)}]
    } else {
        set extra [expr {max(0.0, $spacing / 20.0 - $single)}]
    }
    $real tag configure $tag -font $Fonts($fontKey) -foreground [expr {[string match #?????? $color] ? $color : "#000000"}] \
        -background [lindex $::lw::highlightColors $highlight] \
        -offset [format %.2fp [expr {($position == 1 ? 0.35 : $position == 2 ? -0.15 : 0.0) * $points * $zoom}]] \
        -justify [expr {$alignment in {center right} ? $alignment : "left"}] \
        -lmargin1 [lw::points $w [expr {max(0, $indent + $first)}]] -lmargin2 [lw::points $w [expr {max(0, $indent)}]] \
        -rmargin [lw::points $w $right] -spacing1 [lw::points $w [expr {$before + $extra * 20}]] \
        -spacing2 [lw::points $w [expr {$extra * 20}]] -spacing3 [lw::points $w $after]
    return $tag
}

# Forget the tags and fonts of this widget's styles (the zoom changed).
proc lw::dropStyles {w} {
    variable D
    foreach key [array names D "$w,tag,*"] { ::lw::tk$w.text tag delete $D($key) }
    array unset D "$w,tag,*"
    set D($w,signature) ""
}

proc lw::tabSettings {w} {
    set stops {}
    set text [dict get [lw::state $w page] tabs]
    if {$text ne ""} { set stops [split $text ,] }
    # After the document's own stops the usual ones follow every 28 points.
    set last [expr {[llength $stops] ? [lindex $stops end] : 0}]
    for {set i 0} {$i < 8} {incr i} { lappend stops [incr last 28] }
    return [lmap stop $stops {format %.2fp [expr {$stop * [lw::zoom $w]}]}]
}

proc lw::render {w} {
    variable D
    set real ::lw::tk$w.text
    set line $D($w,line)
    set signature ""
    foreach key {runs annotations revisions markers misspelled page} { append signature [lw_json_raw $line $key] }
    set D($w,applying) 1
    try {
        # A selection made backwards keeps its cursor at the start.
        set backwards [expr {[llength [$real tag ranges sel]] && [$real compare insert == sel.first]}]
        if {$signature ne $D($w,signature)} {
            set D($w,signature) $signature
            set D($w,markers) [lw_json_raw $line markers]
            set view [lindex [$real yview] 0]
            $real delete 1.0 end
            foreach tag {mark gutter misspelled tablecell} { $real tag remove $tag 1.0 end }
            set D($w,ins) {}
            $real configure -tabs [lw::tabSettings $w]
            set chunks {}
            foreach run [lw::state $w runs] {
                lappend chunks [dict get $run text] [list [lw::styleTag $w [dict get $run style]]]
            }
            if {[llength $chunks]} { $real insert end {*}$chunks }
            foreach index [$real search -all "\f" 1.0 end] { $real tag add pagebreak $index "$index + 1 indices" }
            lw::placeImages $w
            lw::placeMarkers $w
            foreach m [lw::state $w annotations] {
                set a [lw::idx $w [dict get $m first]]
                set b [lw::idx $w [dict get $m last]]
                switch -- [dict get $m kind] {
                    link - footnote { $real tag add [dict get $m kind] $a $b }
                    comment { $real tag add [expr {[dict get $m data] eq "resolved" ? "resolved" : "comment"}] $a $b }
                    table { lw::renderTable $w $m }
                }
            }
            foreach r [lw::state $w revisions] {
                $real tag add revision [lw::idx $w [dict get $r first]] [lw::idx $w [dict get $r last]]
            }
            foreach range [lw::state $w misspelled] {
                $real tag add misspelled [lw::idx $w [lindex $range 0]] [lw::idx $w [lindex $range 1]]
            }
            foreach tag {table gutter pagebreak resolved comment link footnote revision misspelled sel} { $real tag raise $tag }
            $real yview moveto $view
        }
        $real tag remove sel 1.0 end
        set a [lw::idx $w [lw::state $w first]]
        set b [lw::idx $w [lw::state $w last]]
        if {[lw::state $w first] < [lw::state $w last]} { $real tag add sel $a $b }
        if {$backwards && [$real compare $a < $b]} { lassign [list $b $a] a b }
        $real mark set insert $b
        $real mark set [tk::TextAnchor $w.text] $a
        $real see insert
    } finally {
        set D($w,applying) 0
    }
    lw::updateStatus $w
}

# ---- Images

proc lw::base64 {text} { return [binary decode base64 $text] }

# A Tk photo of the picture in these bytes, at least `want` pixels in size if it is that large.
proc lw::photo {bytes want} {
    set jpeg [string match "\xff\xd8\xff*" $bytes]
    if {!$jpeg && ![string match "\x89PNG\r\n\x1a\n*" $bytes]} {
        error "Invalid or oversized image: expected PNG or JPEG."
    }
    set image [image create photo]
    if {[catch {
        if {$jpeg} {
            lw_image_jpeg $image $bytes $want
        } else {
            if {[binary scan $bytes @16IuIu wide high] == 2 && ($wide > 12000 || $high > 12000)} {
                error "the image is larger than 12000 pixels"
            }
            $image configure -format png -data $bytes
        }
        if {![image width $image] || ![image height $image]} { error "the image is empty" }
    } message]} {
        image delete $image
        error "Invalid or oversized image: $message."
    }
    return $image
}

proc lw::imageOptions {m} {
    set options [split [dict get $m options] ,]
    return [expr {[llength $options] == 6 ? $options : {0 0 0 0 0 0}}]
}

# The picture as it is shown: cropped, turned and scaled to its width in points.
proc lw::shownImage {w m} {
    lassign [lw::imageOptions $m] rotation left top right bottom wrap
    set width [expr {max(1, round([lw::pixels $w [dict get $m level]]))}]
    set source [lw::photo [lw::base64 [dict get $m data]] [expr {$width * 2}]]
    try {
        set wide [expr {[image width $source] * (100 - $left - $right)}]
        set high [expr {[image height $source] * (100 - $top - $bottom)}]
        if {$rotation in {90 270}} { lassign [list $high $wide] wide high }
        set height [expr {max(1, round(min([lw::pixels $w 600], double($width) * $high / $wide)))}]
        set image [image create photo]
        lw_image_place $image $source $width $height $rotation $left $top $right $bottom
    } finally { image delete $source }
    return $image
}

proc lw::placeImages {w} {
    variable D
    set real ::lw::tk$w.text
    set kept {}
    foreach m [lw::state $w annotations] {
        if {[dict get $m kind] ne "image"} continue
        # Pictures are made again only when they, their settings or the zoom change.
        set key [list [string length [dict get $m data]] [zlib crc32 [dict get $m data]] [dict get $m level] [dict get $m options] [lw::zoom $w]]
        if {![dict exists $kept $key]} {
            if {[dict exists $D($w,images) $key]} {
                dict set kept $key [dict get $D($w,images) $key]
            } elseif {[catch {lw::shownImage $w $m} image]} {
                continue ;# the placeholder character stays
            } else { dict set kept $key $image }
        }
        set at [lw::idx $w [dict get $m first]]
        set tags [$real tag names $at]
        $real delete $at
        $real image create $at -image [dict get $kept $key] -align baseline -padx 2
        foreach tag $tags { $real tag add $tag $at }
    }
    dict for {key image} $D($w,images) { if {![dict exists $kept $key]} { image delete $image } }
    set D($w,images) $kept
}

# ---- List bullets and numbers, table cells

# A table's settings: header rows, border, column widths, cell codes.
proc lw::tableSettings {m} {
    set parts [split [dict get $m options] ";"]
    return [expr {[llength $parts] == 4 ? $parts : {0 1 "" ""}}]
}

proc lw::placeMarkers {w} {
    variable D
    set real ::lw::tk$w.text
    # position -> {text tag, left edge of the paragraph's text in points}
    set marks {}
    set end [lw::state $w characters]
    foreach marker [lw::state $w markers] {
        lassign $marker at label
        dict set marks $at [list $label list]
    }
    set text ""
    foreach m [lw::state $w annotations] {
        if {[dict get $m kind] ne "table"} continue
        if {$text eq ""} { set text [lw::documentText $w] }
        set columns [dict get $m level]
        set cells [split [lindex [lw::tableSettings $m] 3] ,]
        set at [dict get $m first]
        set cell 0
        while {$at < [dict get $m last]} {
            set joined [expr {[lindex $cells $cell] >= 10}]
            dict set marks $at [list "[expr {$cell / $columns + 1}],[expr {$cell % $columns + 1}][expr {$joined ? "←" : ""}]" cell]
            set next [string first \n $text $at]
            if {$next < 0} break
            set at [expr {$next + 1}]
            incr cell
        }
    }
    set inserted {}
    # From the last to the first, so that the positions before them still hold.
    foreach at [lsort -integer -decreasing [dict keys $marks]] {
        lassign [dict get $marks $at] label kind
        set index [lw::idx $w $at]
        if {$at < $end} {
            set style [lsearch -inline [$real tag names $index] style*]
        } else { set style [lw::styleTag $w [lw::state $w typing]] }
        if {$style eq ""} continue
        if {$kind eq "cell"} {
            set label "$label "
            set font [lw::gutterFont $w]
            set start [lw::pixels $w 40]
        } else {
            # The marker ends a little before the paragraph's text.
            set label "$label  "
            set font [$real tag cget $style -font]
            set start [winfo fpixels $w.text [$real tag cget $style -lmargin1]]
        }
        set tag "mark[expr {max(0, round($start - [font measure $font $label]))}]"
        $real tag configure $tag -lmargin1 [string range $tag 4 end]
        $real insert $index $label [list $style $tag mark {*}[expr {$kind eq "cell" ? {gutter} : {}}]]
        $real tag raise $tag $style
        lappend inserted [list $at [string length $label]]
    }
    set D($w,ins) [lreverse $inserted]
}

proc lw::gutterFont {w} {
    variable Fonts
    set size [expr {max(1, round(8 * [lw::zoom $w]))}]
    if {![info exists Fonts(gutter,$size)]} { set Fonts(gutter,$size) [font create {*}[font actual TkDefaultFont] -size $size] }
    return $Fonts(gutter,$size)
}

# Tk cannot lay cells out side by side: each cell is shown as a framed line of its own with
# its row and column number, its background colour, and shading for header rows.
proc lw::renderTable {w m} {
    set real ::lw::tk$w.text
    lassign [lw::tableSettings $m] header border widths cells
    set cells [split $cells ,]
    set columns [dict get $m level]
    $real tag add table [lw::idx $w [dict get $m first]] [lw::idx $w [dict get $m last]]
    $real tag configure table -lmargin2 [expr {round([lw::pixels $w 40])}]
    set cell 0
    foreach pair $::lw::D($w,ins) {
        set at [lindex $pair 0]
        if {$at < [dict get $m first] || $at >= [dict get $m last]} continue
        set from "[lw::idx $w $at] - [lindex $pair 1] indices"
        set color [expr {[llength $cells] > $cell ? [lindex $cells $cell] % 10 : 0}]
        set tag cell[expr {$border > 0}],[expr {$color ? $color : $cell / $columns < $header ? "head" : "plain"}]
        $real tag configure $tag -relief [expr {$border > 0 ? "solid" : "flat"}] -borderwidth [expr {$border > 0}] \
            -background [expr {$color ? [lindex $::lw::highlightColors $color] : [string match *head $tag] ? "#e2e8f0" : "#f7f7f7"}]
        $real tag lower $tag
        $real tag add $tag $from "[lw::idx $w $at] lineend + 1 indices"
        incr cell
    }
}

# ---------------------------------------------------------------------------------
# Status line and toolbar state

proc lw::plural {n unit} { return "$n $unit[expr {$n == 1 ? "" : "s"}]" }
proc lw::displayName {w} {
    variable D
    return [expr {$D($w,file) ne "" ? [file tail $D($w,file)] : $D($w,untitled)}]
}

proc lw::counts {w text} { return [list [lw::words $text] [string length $text] [lw::paragraphs $text]] }

proc lw::countSummary {w} {
    variable D
    set unit [lindex {word character paragraph} $D($w,count)]
    set text [lw::documentText $w]
    set whole [lw::plural [lindex [lw::counts $w $text] $D($w,count)] $unit]
    set a [lw::state $w first]
    set b [lw::state $w last]
    if {$a == $b} { return $whole }
    return "[lindex [lw::counts $w [string range $text $a $b-1]] $D($w,count)] of $whole selected"
}

proc lw::countMenu {w x y} {
    variable D
    set m $w.countmenu
    if {![winfo exists $m]} { menu $m }
    $m delete 0 end
    foreach n [lw::counts $w [lw::documentText $w]] unit {word character paragraph} value {0 1 2} {
        $m add radiobutton -label [lw::plural $n $unit] -variable ::lw::D($w,count) -value $value -command [list lw::updateStatus $w]
    }
    tk_popup $m $x $y
}

# The style shown in the toolbar: the heading level at the cursor, else Title or Body.
proc lw::paragraphStyleHere {w} {
    set at [lw::state $w first]
    foreach m [lw::state $w annotations] {
        if {[dict get $m kind] eq "heading" && [dict get $m first] <= $at && $at <= [dict get $m last]} { return "Heading [dict get $m level]" }
    }
    set style [lw::state $w typing]
    if {[dict get $style size] == 56 && [dict get $style bold] && [dict get $style alignment] eq "center"} { return Title }
    return Body
}

proc lw::updateStatus {w} {
    variable D
    if {![info exists D($w,built)]} return
    set dirty [lw::state $w dirty]
    wm title $w "[expr {$dirty ? "• " : ""}][lw::displayName $w] — LeanWrite"
    set status "[lw::countSummary $w]   ·   [expr {$dirty ? "Unsaved changes" : ($D($w,file) ne "" ? "Saved" : "New document")}]   ·   LeanWrite"
    if {abs([lw::zoom $w] - 1) > 0.01} { append status "   ·   [expr {round([lw::zoom $w] * 100)}]%" }
    switch -- $D($w,format) {
        txt { append status "   ·   Plain text file" }
        odt { append status "   ·   OpenDocument file" }
    }
    if {[lw::state $w tracking]} { append status "   ·   Tracking changes" }
    if {[lw::privateMode]} { append status "   ·   Private mode" }
    $w.status configure -text $status
    set style [lw::state $w typing]
    set D($w,ui,updating) 1
    foreach k {bold italic underline strike position highlight} { set D($w,ui,$k) [dict get $style $k] }
    set D($w,ui,tracking) [lw::state $w tracking]
    set D($w,ui,font) [dict get $style font]
    set size [expr {[dict get $style size] / 2.0}]
    set D($w,ui,size) [expr {$size == int($size) ? int($size) : $size}]
    set D($w,ui,align) [dict get $style alignment]
    set D($w,ui,style) [lw::paragraphStyleHere $w]
    set color [dict get $style color]
    $w.tools.color configure -background [expr {[string match #?????? $color] ? $color : "#000000"}]
    set D($w,ui,updating) 0
    if {$D($w,ui,ruler)} { lw::drawRuler $w }
    lw::updateWindowMenus
}

# ---------------------------------------------------------------------------------
# The ruler: the indents of the paragraph at the cursor and the document's tab stops.
# Drag a marker to move it, click an empty place to add a tab stop, drag a tab stop off
# the ruler to remove it.

proc lw::rulerMetrics {w} {
    set left [expr {[winfo rootx $w.text] - [winfo rootx $w.ruler] + [$w.text cget -padx] + [$w.text cget -borderwidth]}]
    set k [lw::pixels $w 1]
    set width [expr {max(72.0, ([winfo width $w.text] - 2 * ([$w.text cget -padx] + [$w.text cget -borderwidth])) / $k)}]
    return [list $left $k $width]
}

proc lw::tabStops {w} {
    set text [dict get [lw::state $w page] tabs]
    return [expr {$text eq "" ? {} : [split $text ,]}]
}

# The markers: {kind points} for the first-line, left and right indents and the tab stops.
proc lw::rulerMarkers {w} {
    set style [lw::state $w typing]
    set width [lindex [lw::rulerMetrics $w] 2]
    set markers [list [list first [expr {([dict get $style indent] + [dict get $style firstIndent]) / 20.0}]] \
        [list left [expr {[dict get $style indent] / 20.0}]] [list right [expr {$width - [dict get $style rightIndent] / 20.0}]]]
    set i 0
    foreach stop [lw::tabStops $w] { lappend markers [list tab$i $stop]; incr i }
    return $markers
}

proc lw::drawRuler {w} {
    variable D
    set c $w.ruler
    lassign [lw::rulerMetrics $w] x0 k width
    $c delete all
    $c create rectangle $x0 2 [expr {$x0 + $width * $k}] 22 -fill white -outline ""
    for {set i 0} {$i * 9.0 <= $width} {incr i} {
        set x [expr {$x0 + $i * 9.0 * $k}]
        if {$i % 8 == 0} {
            if {$i} { $c create text $x 12 -text [expr {$i / 8}] -fill #777 -font [lw::gutterFont $w] }
        } else {
            set half [expr {$i % 4 == 0 ? 4 : 2}]
            $c create line $x [expr {12 - $half}] $x [expr {13 + $half}] -fill #aaa
        }
    }
    foreach marker [lw::rulerMarkers $w] {
        lassign $marker kind points
        if {[info exists D($w,drag)] && [lindex $D($w,drag) 0] eq $kind} { set points [lindex $D($w,drag) 1] }
        set x [expr {$x0 + $points * $k}]
        switch -glob -- $kind {
            first { $c create polygon [expr {$x - 5}] 1 [expr {$x + 5}] 1 $x 9 -fill #1a55c4 }
            tab* { $c create line $x 13 $x 21 [expr {$x + 5}] 21 -width 2 -fill black }
            default { $c create polygon [expr {$x - 5}] 23 [expr {$x + 5}] 23 $x 15 -fill #1a55c4 }
        }
    }
}

proc lw::rulerPress {w x y} {
    variable D
    lassign [lw::rulerMetrics $w] x0 k width
    set points [expr {($x - $x0) / $k}]
    unset -nocomplain D($w,drag)
    set near {}
    foreach marker [lw::rulerMarkers $w] {
        lassign $marker kind at
        if {abs($points - $at) * $k <= 6} { lappend near $kind }
    }
    # The first-line marker is the upper one; the others are below.
    if {$y < 12 && "first" in $near} { set kind first } elseif {[llength $near]} {
        set kind [lindex [concat [lsearch -all -inline -not $near first] $near] 0]
    } else {
        if {$points >= 1 && $points <= $width} { lw::setTabStops $w [concat [lw::tabStops $w] [expr {round($points)}]] }
        return
    }
    set D($w,drag) [list $kind $points]
}

proc lw::rulerDrag {w x} {
    variable D
    if {![info exists D($w,drag)]} return
    lassign [lw::rulerMetrics $w] x0 k width
    lset D($w,drag) 1 [expr {max(0.0, min(($x - $x0) / $k, $width))}]
    lw::drawRuler $w
}

proc lw::rulerRelease {w y} {
    variable D
    if {![info exists D($w,drag)]} return
    lassign $D($w,drag) kind points
    unset D($w,drag)
    if {[string match tab* $kind]} {
        set i [string range $kind 3 end]
        set stops [lw::tabStops $w]
        if {$y < -20 || $y > 44} { set stops [lreplace $stops $i $i] } else { lset stops $i [expr {round($points)}] }
        lw::setTabStops $w $stops
    } else { lw::setIndent $w $kind $points }
}

proc lw::setIndent {w kind points} {
    set style [lw::state $w typing]
    set width [lindex [lw::rulerMetrics $w] 2]
    set left [expr {[dict get $style indent] / 20.0}]
    set first [expr {$left + [dict get $style firstIndent] / 20.0}]
    set right [expr {[dict get $style rightIndent] / 20.0}]
    switch -- $kind {
        first { set first [expr {max(0.0, min($points, $width - $right - 36))}] }
        left { set left [expr {max(0.0, min($points, $width - $right - 36))}] }
        right { set right [expr {max(0.0, min($width - $points, $width - max($left, $first) - 36))}] }
    }
    lw::command $w [lw::op paragraph indent [list n [expr {round($left * 20)}]] firstIndent [list n [expr {round(($first - $left) * 20)}]] \
        rightIndent [list n [expr {round($right * 20)}]]]
}

proc lw::setTabStops {w stops} {
    set stops [lsort -integer -unique [lmap stop $stops { if {$stop < 1 || $stop > 2880} continue; set stop }]]
    lw::command $w [lw::op page tabs [list s [join $stops ,]]]
}

# ---------------------------------------------------------------------------------
# Selection and editing through the Text class bindings

proc lw::widgetSelection {w} {
    set real ::lw::tk$w.text
    if {[llength [$real tag ranges sel]]} {
        return [list [lw::count $w sel.first] [lw::count $w sel.last]]
    }
    set n [lw::count $w insert]
    return [list $n $n]
}

proc lw::syncSelection {w} {
    variable D
    if {![info exists D($w,applying)] || $D($w,applying)} return
    set real ::lw::tk$w.text
    lassign [lw::widgetSelection $w] a b
    # The cursor never stays inside a bullet, a number or a cell's label.
    if {$a == $b && [$real compare insert != [lw::idx $w $a]]} { $real mark set insert [lw::idx $w $a] }
    if {$a == [lw::state $w first] && $b == [lw::state $w last]} return
    if {[catch {lw::call $w [lw::op select first [list n $a] last [list n $b]] 0} message options]} {
        lw::showError $message $options
    }
    # X11: what is selected can be pasted with the middle button, except in Private mode.
    if {$a < $b && !$::lw::windows && ![lw::privateMode]} { selection own -selection PRIMARY $w.text }
    # A new empty list item shows its marker only while the cursor is in it.
    if {[lw_json_raw $D($w,line) markers] ne $D($w,markers)} { after idle [list lw::renderLater $w] }
}

proc lw::renderLater {w} {
    variable D
    if {[info exists D($w,built)] && !$D($w,applying)} { lw::render $w }
}

proc lw::primarySelection {w offset max} {
    if {[lw::privateMode]} { return "" }
    return [string range [lw::documentText $w] [expr {[lw::state $w first] + $offset}] [expr {min([lw::state $w last], [lw::state $w first] + $offset + $max) - 1}]]
}

proc lw::replace {w a b text {operation replace}} {
    set b [expr {min($b, [lw::state $w characters])}]
    set a [expr {max(0, min($a, $b))}]
    if {$a == $b && $text eq ""} return
    lw::command $w [lw::op $operation first [list n $a] last [list n $b] text [list s $text]]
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
            set n [lw::count $w [lindex $args 1]]
            lw::replace $w $n $n $text
        }
        delete {
            set first [$real index [lindex $args 1]]
            set last [expr {[llength $args] > 2 ? [$real index [lindex $args 2]] : [$real index "$first + 1 indices"]}]
            lw::replace $w [lw::count $w $first] [lw::count $w $last] ""
        }
        replace {
            set text ""
            foreach {chars tags} [lrange $args 3 end] { append text $chars }
            lw::replace $w [lw::count $w [lindex $args 1]] [lw::count $w [lindex $args 2]] $text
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

proc lw::inList {w} { return [dict get [lw::state $w typing] list] }
# The character at a position of the document, or "" at its end.
proc lw::charAt {w n} { return [string index [lw::documentText $w] $n] }
proc lw::atParagraphStart {w} {
    set at [lw::state $w first]
    return [expr {$at == [lw::state $w last] && ($at == 0 || [lw::charAt $w [expr {$at - 1}]] eq "\n")}]
}

# Typing. "type" is a replacement to which the engine applies smart quotes and dashes when
# those are switched on. In a list, Return on an empty item ends the list and Tab at the
# start of an item moves it a level deeper.
proc lw::typed {w text} {
    if {$text eq ""} return
    lw::syncSelection $w
    if {[lw::inList $w] && [lw::atParagraphStart $w]} {
        if {$text eq "\n" && [lw::charAt $w [lw::state $w first]] in {"" "\n"}} { lw::makeList $w none; return }
        if {$text eq "\t"} { lw::makeList $w deeper; return }
    }
    lw::replace $w [lw::state $w first] [lw::state $w last] $text type
}

proc lw::erase {w forward} {
    lw::syncSelection $w
    set a [lw::state $w first]
    set b [lw::state $w last]
    if {$a == $b} {
        if {$forward} { incr b } elseif {[lw::inList $w] && [lw::atParagraphStart $w]} {
            # Backspace at the start of an item makes it an ordinary paragraph.
            lw::makeList $w none
            return
        } elseif {$a == 0} return else { incr a -1 }
    }
    lw::replace $w $a $b ""
}

proc lw::backTab {w} {
    lw::syncSelection $w
    if {[lw::inList $w]} { lw::makeList $w shallower }
}

# Left and Right count the document's characters, so they step over bullets and labels.
proc lw::step {w by select} {
    lw::syncSelection $w
    set real ::lw::tk$w.text
    set target [lw::idx $w [expr {max(0, min([lw::state $w characters], [lw::count $w insert] + $by))}]]
    if {$select} { tk::TextKeySelect $w.text $target } elseif {[llength [$real tag ranges sel]]} {
        tk::TextSetCursor $w.text [lw::idx $w [lw::state $w [expr {$by < 0 ? "first" : "last"}]]]
    } else { tk::TextSetCursor $w.text $target }
    lw::syncSelection $w
}

# Control-Left, by the document's text: Tk's own would stop inside bullets and labels.
proc lw::previousWord {w select} {
    set n [lw::count $w insert]
    set start [expr {max(0, $n - 2000)}]
    set before [string range [lw::documentText $w] $start $n-1]
    set n [expr {[regexp -indices {\w+\W*$} $before word] ? $start + [lindex $word 0] : $start}]
    if {$select} { tk::TextKeySelect $w.text [lw::idx $w $n] } else { tk::TextSetCursor $w.text [lw::idx $w $n] }
    lw::syncSelection $w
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
# Clipboard. Other programs get plain text (and RTF on X11). LeanWrite windows also share
# the formatting and structure, through lw::clip, as long as the system clipboard still
# holds what was copied. In Private mode the system clipboard is left alone.

proc lw::systemClipboard {} {
    if {[catch {clipboard get -type UTF8_STRING} text] && [catch {clipboard get} text]} { return "" }
    return $text
}

proc lw::copy {w {cut 0}} {
    variable clip
    lw::syncSelection $w
    if {[lw::state $w first] == [lw::state $w last]} { bell; return }
    if {[catch {lw::copySelection $w} message options]} { lw::showError $message $options; return }
    if {![lw::privateMode]} {
        clipboard clear -displayof $w
        clipboard append -displayof $w -- [dict get $clip text]
        if {!$::lw::windows} {
            foreach type {text/rtf application/rtf} { clipboard append -displayof $w -type $type -format STRING -- [dict get $clip rtf] }
        }
    }
    dict set clip system [lw::systemClipboard]
    if {$cut} { lw::replace $w [lw::state $w first] [lw::state $w last] "" }
}

proc lw::paste {w {plain 0}} {
    variable clip
    lw::syncSelection $w
    set a [lw::state $w first]
    set b [lw::state $w last]
    set system [lw::systemClipboard]
    if {$clip ne "" && [dict get $clip system] eq $system} {
        lw::command $w [lw::pasteRequest $a $b $plain]
        return
    }
    set text [lw::cleanText $system]
    if {$text eq ""} { bell; return }
    lw::replace $w $a $b $text
}

# The middle button on X11 pastes the selection, as plain text.
proc lw::pastePrimary {w x y} {
    if {[catch {selection get -displayof $w -selection PRIMARY -type UTF8_STRING} text]} return
    $w.text mark set insert @$x,$y
    ::lw::tk$w.text tag remove sel 1.0 end
    lw::syncSelection $w
    lw::replace $w [lw::state $w first] [lw::state $w last] [lw::cleanText $text]
}

# ---------------------------------------------------------------------------------
# Actions: formatting

proc lw::act {w args} {
    set good [lw::command $w [lw::op {*}$args]]
    if {[winfo exists $w.text]} { focus $w.text }
    return $good
}
proc lw::fmt {w kind} { lw::act $w format kind [list s $kind] }
proc lw::align {w alignment} { lw::act $w paragraph alignment [list s $alignment] }
proc lw::makeList {w kind} { lw::act $w setList kind [list s $kind] }
proc lw::resize {w bigger} { lw::act $w resize bigger [list b $bigger] }
proc lw::highlight {w value} { lw::act $w setStyle highlight [list n $value] }
proc lw::paragraphStyle {w name} { lw::act $w paragraphStyle name [list s $name] }

proc lw::position {w value} {
    lw::syncSelection $w
    lw::act $w setStyle position [list n [expr {[dict get [lw::state $w typing] position] == $value ? 0 : $value}]]
}

# Back to the font and size of new documents, without any character formatting.
proc lw::clearFormatting {w} {
    lw::act $w setStyle font [list s [lw::pref defaultFont]] size [list n [lw::pref defaultSize]] bold {b 0} italic {b 0} underline {b 0} \
        strike {b 0} position {n 0} highlight {n 0} color {s auto}
}

# Half an inch: 720 twentieths of a point.
proc lw::shiftIndent {w delta} {
    lw::syncSelection $w
    set style [lw::state $w typing]
    set indent [expr {max(0, min(14400, [dict get $style indent] + $delta))}]
    # A hanging first line cannot start left of the page margin.
    lw::act $w paragraph indent [list n $indent] firstIndent [list n [expr {max(-$indent, [dict get $style firstIndent])}]]
}

proc lw::copyStyle {w} { lw::syncSelection $w; set ::lw::copiedStyle [lw_json_raw $::lw::D($w,line) typing] }
proc lw::pasteStyle {w} {
    variable copiedStyle
    if {$copiedStyle eq ""} { bell; return }
    set style [lw_json_parse $copiedStyle]
    set args {}
    foreach key {font size color colorSpace bold italic underline strike position highlight alignment indent firstIndent rightIndent
                 lineSpacing lineMultiple spaceBefore spaceAfter} { lappend args $key [list r [lw_json_raw $copiedStyle $key]] }
    lw::act $w pasteStyle {*}$args
}

proc lw::changeFamily {w} {
    variable D
    if {$D($w,ui,updating)} return
    set family [string trim $D($w,ui,font)]
    if {$family eq ""} return
    lw::act $w setStyle font [list s $family]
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
    lw::act $w setStyle size [list n [expr {round($size * 2)}]]
}

proc lw::chooseColor {w} {
    set style [lw::state $w typing]
    set current [expr {[string match #?????? [dict get $style color]] ? [dict get $style color] : "#000000"}]
    set color [tk_chooseColor -parent $w -initialcolor $current -title "Text color"]
    if {$color eq ""} return
    lassign [winfo rgb $w $color] r g b
    lw::act $w setStyle color [list s [format #%02x%02x%02x [expr {$r / 257}] [expr {$g / 257}] [expr {$b / 257}]]]
}
proc lw::automaticColor {w} { lw::act $w setStyle color {s auto} }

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
        $values {5 {multiple {at least}}}]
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
    lw::act $w paragraph {*}$args
}

proc lw::pageLayout {w} {
    set page [lw::state $w page]
    set keys {width height left right top bottom header footer numbers}
    set values {}
    foreach key $keys { lappend values [dict get $page $key] }
    set result [lw::ask $w "Page layout" "Dimensions in whole points. Saved in .leanwrite documents; printing needs the macOS app." \
        {Width Height "Left margin" "Right margin" "Top margin" "Bottom margin" Header Footer "Page numbers (0/1)"} $values]
    if {$result eq ""} return
    set args {}
    foreach key $keys value $result i {0 1 2 3 4 5 6 7 8} {
        if {$i < 6 || $i == 8} {
            if {![string is digit -strict $value] || [string length $value] > 6 || ($i == 8 && $value > 1)} {
                lw::showError "Enter nonnegative whole numbers for dimensions, and 0 or 1 for page numbers."
                return
            }
            lappend args $key [list [expr {$i == 8 ? "b" : "n"}] [scan $value %d]]
        } else {
            lappend args $key [list s $value]
        }
    }
    lw::act $w page {*}$args
}

# ---------------------------------------------------------------------------------
# Actions: structure

proc lw::pageBreak {w} {
    lw::syncSelection $w
    lw::replace $w [lw::state $w first] [lw::state $w last] "\f"
}

proc lw::annotate {w kind title} {
    lw::syncSelection $w
    set result [lw::ask $w $title "" {"Text / name"} {""}]
    if {$result eq ""} return
    lw::act $w annotate kind [list s $kind] text [list s [lindex $result 0]]
}

proc lw::heading {w} {
    lw::syncSelection $w
    set result [lw::ask $w "Mark selected text as a heading" "" {"Level (1–6)"} {1}]
    if {$result eq ""} return
    set level [lindex $result 0]
    if {$level ni {1 2 3 4 5 6}} { lw::showError "Heading level must be 1 to 6."; return }
    if {[lw::state $w first] == [lw::state $w last]} { lw::showError "Select the heading text first."; return }
    lw::act $w annotate kind {s heading} level [list n $level]
}

proc lw::footnote {w} {
    lw::syncSelection $w
    set result [lw::ask $w "Insert page-bottom footnote" "" {"Note text"} {""}]
    if {$result eq ""} return
    if {![lw::command $w [lw::op insertFootnote text [list s [lindex $result 0]]] 0]} return
    # Leave the cursor after the marker: a selected marker would be replaced by the next key.
    lw::selectRange $w [lw::state $w last] [lw::state $w last]
}

proc lw::selectRange {w a b} {
    lw::call $w [lw::op select first [list n $a] last [list n $b]]
    focus $w.text
}

proc lw::reference {w} {
    lw::syncSelection $w
    set result [lw::ask $w "Insert text from a bookmark" "" {"Bookmark name"} {""}]
    if {$result eq ""} return
    if {![lw::command $w [lw::op insertReference target [list s [lindex $result 0]]] 0]} return
    # Leave the cursor after the new text: if it stayed selected, the next key would replace it (#12).
    lw::selectRange $w [lw::state $w last] [lw::state $w last]
}

# Page numbers come from laying out the printed pages, which only the macOS app does.
proc lw::updateFields {w} {
    set pages 0
    set contents 0
    set text [lw::documentText $w]
    foreach m [lw::state $w annotations] {
        switch -- [dict get $m kind] {
            pagenumber - pagecount { set pages 1 }
            toc { if {[regexp {\t\d+\n} [string range $text [dict get $m first] [dict get $m last]-1]]} { set contents 1 } }
        }
    }
    if {$pages} {
        lw::showError "This document has page number or page count fields. Only the macOS app lays out pages, so updating here would make them wrong. Nothing was changed."
        return
    }
    if {$contents && ![lw::confirm "Update the contents list without page numbers?" "Only the macOS app lays out pages. The updated list will show the headings but no page numbers."]} return
    lw::act $w updateFields
}

proc lw::table {w} {
    lw::syncSelection $w
    set result [lw::ask $w "Insert a table" "" {"Rows (1–100)" "Columns (1–20)"} {3 2}]
    if {$result eq ""} return
    lassign $result rows columns
    if {![string is digit -strict $rows] || ![string is digit -strict $columns]} { lw::showError "Enter whole numbers."; return }
    if {![lw::command $w [lw::op insertTable rows [list n [scan $rows %d]] columns [list n [scan $columns %d]]] 0]} return
    # Select only the first cell's placeholder, "Cell 1,1", so that typing replaces that.
    set start [lw::state $w first]
    lw::selectRange $w $start [expr {$start + 8}]
}

proc lw::currentTable {w} {
    set at [lw::state $w first]
    foreach m [lw::state $w annotations] {
        if {[dict get $m kind] eq "table" && [dict get $m first] <= $at && $at < [dict get $m last]} { return $m }
    }
    return ""
}
proc lw::tableAction {w action args} { lw::act $w table action [list s $action] {*}$args }

proc lw::tableSetting {w key} {
    lw::syncSelection $w
    set table [lw::currentTable $w]
    if {$table eq ""} return
    lassign [lw::tableSettings $table] header border widths cells
    switch -- $key {
        header { set now $header; set title "Header rows"; set label "Rows repeated at the top of each printed page (0 for none)" }
        border { set now $border; set title "Table borders"; set label "Border width in points (0 to 8; 0 for none)" }
        widths {
            set now [expr {$widths ne "" ? $widths : [join [lrepeat [dict get $table level] 1] ,]}]
            set title "Column widths"
            set label "One number per column, separated by commas. 1,2 makes the second column twice as wide (in print)."
        }
    }
    set result [lw::ask $w $title $label {Value} [list $now]]
    if {$result eq ""} return
    set value [string map {" " ""} [lindex $result 0]]
    if {$key eq "widths"} { lw::tableAction $w set widths [list s $value]; return }
    if {![string is digit -strict $value] || [string length $value] > 6} { lw::showError "Enter a whole number."; return }
    lw::tableAction $w set $key [list n [scan $value %d]]
}

proc lw::insertImage {w {path ""}} {
    if {$path eq ""} { set path [tk_getOpenFile -parent $w -title "Insert image" -filetypes {{"PNG or JPEG image" {.png .jpg .jpeg}}}] }
    if {$path eq ""} return
    if {[catch {
        if {[file size $path] > 3000000} { error "Images must be at most 3 MB." }
        set data [lw::readBounded $path 3000000 image]
        if {![string match "\x89PNG*" $data] && ![string match "\xff\xd8\xff*" $data]} { error "Choose a PNG or JPEG image." }
        image delete [lw::photo $data 100]
    } message]} { lw::showError $message; return }
    lw::syncSelection $w
    set result [lw::ask $w "Image caption and display width" "" {"Caption / alt text" "Width (points, 1–480)"} {"" 240}]
    if {$result eq ""} return
    lassign $result caption width
    if {![string is digit -strict $width] || [scan $width %d] < 1 || [scan $width %d] > 480} { lw::showError "Width must be 1 to 480 points."; return }
    lw::act $w insertImage data [list s [binary encode base64 $data]] caption [list s $caption] width [list n [scan $width %d]]
}

# The selected image, or the one just before the cursor.
proc lw::selectedImage {w} {
    set image [lw::imageAtSelection $w]
    if {$image eq ""} { lw::showError "Select an image, or put the cursor next to it, first." }
    return $image
}

# The selected image, or the one just before the cursor; empty when there is none.
proc lw::imageAtSelection {w} {
    lw::syncSelection $w
    set first [lw::state $w first]
    set last [lw::state $w last]
    set before ""
    foreach m [lw::state $w annotations] {
        if {[dict get $m kind] ne "image"} continue
        set at [dict get $m first]
        if {$at == $first && $last <= $first + 1} { return $m }
        if {$first == $last && $at + 1 == $first} { set before $m }
    }
    return $before
}

proc lw::rotateImage {w degrees} {
    set image [lw::selectedImage $w]
    if {$image eq ""} return
    set options [lw::imageOptions $image]
    lset options 0 [expr {([lindex $options 0] + $degrees + 360) % 360}]
    lw::act $w setImage id [list n [dict get $image id]] options [list s [join $options ,]]
}

proc lw::imageSettings {w} {
    set image [lw::selectedImage $w]
    if {$image eq ""} return
    lassign [lw::imageOptions $image] rotation left top right bottom wrap
    set wraps {none left right}
    set result [lw::ask $w Image "Text wrap is kept in the document and used by the macOS app; here the picture is shown in the line of text." \
        {"Caption / alt text" "Width (points, 1–480)" Rotation "Crop left (%)" "Crop top (%)" "Crop right (%)" "Crop bottom (%)" "Text wrap"} \
        [list [dict get $image text] [dict get $image level] $rotation $left $top $right $bottom [lindex $wraps $wrap]] [list 2 {0 90 180 270} 7 $wraps]]
    if {$result eq ""} return
    foreach value [lrange $result 1 6] {
        if {![string is digit -strict $value] || [string length $value] > 6} { lw::showError "Use whole numbers that are not negative."; return }
    }
    set numbers [lmap value [lrange $result 1 6] {scan $value %d}]
    lw::act $w setImage id [list n [dict get $image id]] caption [list s [lindex $result 0]] width [list n [lindex $numbers 0]] \
        options [list s [join [concat [lrange $numbers 1 5] [lsearch $wraps [lindex $result 7]]] ,]]
}

proc lw::defineStyle {w} {
    lw::syncSelection $w
    set result [lw::ask $w "Save current formatting as a named preset" "" {Name "Paragraph preset (0/1)"} {"My Style" 1}]
    if {$result eq ""} return
    set patch [lw_json_raw $::lw::D($w,line) typing]
    lw::act $w defineStyle name [list s [lindex $result 0]] paragraph [list b [string is true -strict [lindex $result 1]]] patch [list r $patch]
}

proc lw::applyStyle {w} {
    set names [lmap s [lw::state $w styles] {dict get $s name}]
    if {![llength $names]} { lw::showError "Define a named style first (Format > Define Named Style)."; return }
    set result [lw::ask $w "Apply named style" "" {Name} [list [lindex $names 0]] [list 0 $names]]
    if {$result eq ""} return
    lw::act $w applyNamedStyle name [list s [lindex $result 0]]
}

# A click on a link: a #bookmark in the document, or an address for the web browser.
proc lw::followLink {w index} {
    set n [lw::count $w $index]
    foreach m [lw::state $w annotations] {
        if {[dict get $m kind] ne "link" || $n < [dict get $m first] || $n >= [dict get $m last]} continue
        set target [dict get $m text]
        if {[string match "#*" $target]} {
            foreach b [lw::state $w annotations] {
                if {[dict get $b kind] eq "bookmark" && [dict get $b text] eq [string range $target 1 end]} {
                    lw::selectRange $w [dict get $b first] [dict get $b last]
                    return
                }
            }
            lw::showError "Bookmark target no longer exists."
        } elseif {[lw::privateMode]} {
            lw::showError "Private mode is on: links are not opened in other applications."
        } elseif {![regexp -nocase {^(https?://|mailto:)[^\s"<>]+$} $target]} {
            # A document from someone else must not be able to start a program or open a file.
            lw::showError "LeanWrite opens only http, https and mailto links. This one is: $target"
        } elseif {[catch {lw::openOutside $target} message]} { lw::showError $message }
        return
    }
}

# Open an address or a file with the program the desktop uses for it (never through a shell).
proc lw::openOutside {target} {
    if {$::lw::windows} { lw_shell_open $target } else { exec xdg-open $target >& /dev/null & }
}

# ---------------------------------------------------------------------------------
# Actions: review

proc lw::toggleTracking {w} { lw::act $w tracking enabled [list b [expr {![lw::state $w tracking]}]] }

proc lw::reviewerName {w} {
    set note [expr {[lw::privateMode] ? "Private mode is on, so changes are recorded without a name until you turn it off." : ""}]
    set result [lw::ask $w "Name recorded with your tracked changes" $note {"Name (leave empty for none)"} [list [lw::pref author]]]
    if {$result eq ""} return
    if {[catch {lw::setPreferences author [list s [lindex $result 0]]}]} { lw::showError "Use at most 200 characters on one line." }
}

proc lw::revisionSummary {r} {
    set who [expr {[dict get $r author] ne "" ? [dict get $r author] : "Unknown author"}]
    set when [expr {[dict get $r date] ne "" ? [dict get $r date] : "date not recorded"}]
    set what [expr {[dict get $r formatting] ? "Formatting change. Accept keeps the new formatting; Reject puts the old formatting back." : "Previous text: [dict get $r deleted]"}]
    return "$who, $when\n\n$what"
}

proc lw::reviewChanges {w} {
    set changes [lw::state $w revisions]
    if {![llength $changes]} { lw::showError "There are no pending tracked text changes."; return }
    set r [lindex $changes 0]
    lw::selectRange $w [dict get $r first] [dict get $r last]
    if {$::lw::testing} { set choice [lw::nextAnswer] } else {
        set choice [tk_dialog $w.review "Tracked change [dict get $r id]" [lw::revisionSummary $r] questhead 0 Accept Reject Cancel]
    }
    if {$choice < 0 || $choice == 2} return
    lw::act $w review id [list n [dict get $r id]] accept [list b [expr {$choice == 0}]]
}

proc lw::outline {w} {
    set entries [lmap m [lw::state $w outline] {string cat [dict get $m id] ": " [dict get $m text]}]
    if {![llength $entries]} { lw::showError "No headings, bookmarks, or sections yet."; return }
    set result [lw::ask $w "Outline / Go To" "" {"Go to"} [list [lindex $entries 0]] [list 0 $entries]]
    if {$result eq ""} return
    set m [lindex [lw::state $w outline] [lsearch -exact $entries [lindex $result 0]]]
    lw::selectRange $w [dict get $m first] [dict get $m last]
}

proc lw::inspect {w} {
    set entries {}
    foreach m [lw::state $w annotations] {
        set text [dict get $m text]
        if {[dict get $m kind] eq "image"} { set text "image, [dict get $m level] pt: $text" }
        lappend entries "[dict get $m id] [dict get $m kind]: [string range $text 0 80]"
    }
    set none "No comments, notes, links or other annotations"
    if {[llength [lw::state $w revisions]]} {
        append none ". Tracked changes ([llength [lw::state $w revisions]] here) are not listed; use Review > Accept / Reject Next Change."
    }
    set result [lw::ask $w "Inspect / Remove Annotations" [expr {[llength $entries] ? [join $entries \n] : $none}] {"Delete ID (blank = keep)"} {""}]
    if {$result eq "" || [string trim [lindex $result 0]] eq ""} return
    set id [string trim [lindex $result 0]]
    if {![string is digit -strict $id]} { lw::showError "Enter an annotation number."; return }
    lw::act $w removeAnnotation id [list n [scan $id %lld]]
}

# Comment threads. A reply is a comment whose data names the comment it answers; a
# resolved comment has data "resolved". The engine keeps all of it in the document.
proc lw::commentThreads {w} {
    return [lmap m [lw::state $w annotations] {
        if {[dict get $m kind] ne "comment" || [string match reply:* [dict get $m data]]} continue
        set m
    }]
}

proc lw::commentText {w id} {
    set text ""
    foreach m [lw::state $w annotations] {
        if {[dict get $m kind] ne "comment"} continue
        if {[dict get $m id] == $id && ![string match reply:* [dict get $m data]]} {
            set on [string range [lw::documentText $w] [dict get $m first] [expr {min([dict get $m last], [dict get $m first] + 80) - 1}]]
            append text "On “$on”[expr {[dict get $m data] eq "resolved" ? "   — resolved" : ""}]\n\n[dict get $m text]\n"
        } elseif {[dict get $m data] eq "reply:$id"} { append text "\n↳ [dict get $m text]\n" }
    }
    return $text
}

proc lw::showComments {w} {
    variable D
    set f $w.comments
    if {![llength [lw::commentThreads $w]]} { lw::showError "There are no comments. Select some text and choose Review > Add Comment."; return }
    if {![winfo exists $f]} {
        toplevel $f
        wm title $f Comments
        wm transient $f $w
        ttk::frame $f.body -padding 12
        pack $f.body -fill both -expand 1
        ttk::combobox $f.body.list -state readonly -width 60
        text $f.body.text -width 60 -height 12 -wrap word -state disabled -font TkDefaultFont -relief solid -borderwidth 1
        ttk::label $f.body.label -text Reply
        ttk::entry $f.body.reply -textvariable ::lw::D($w,commentReply)
        ttk::frame $f.body.buttons
        foreach {name label} {reply Reply resolve "Resolve / Reopen" delete "Delete Thread"} {
            ttk::button $f.body.buttons.$name -text $label -command [list lw::commentAction $w $name]
            pack $f.body.buttons.$name -side left -padx 3
        }
        ttk::button $f.body.buttons.done -text Done -command [list destroy $f]
        pack $f.body.buttons.done -side right -padx 3
        pack $f.body.list $f.body.text $f.body.label $f.body.reply $f.body.buttons -side top -fill x -pady 3
        bind $f.body.list <<ComboboxSelected>> [list lw::commentChosen $w]
        bind $f.body.reply <Return> [list lw::commentAction $w reply]
        bind $f <Escape> [list destroy $f]
    }
    set D($w,commentReply) ""
    lw::refreshComments $w
    raise $f
    focus $f.body.reply
}

proc lw::commentChosen {w} {
    variable D
    set D($w,comment) [dict get [lindex [lw::commentThreads $w] [$w.comments.body.list current]] id]
    lw::refreshComments $w
}

proc lw::refreshComments {w} {
    variable D
    set f $w.comments.body
    if {![winfo exists $f]} return
    set threads [lw::commentThreads $w]
    if {![llength $threads]} { destroy $w.comments; return }
    set ids [lmap m $threads {dict get $m id}]
    if {$D($w,comment) ni $ids} { set D($w,comment) [lindex $ids 0] }
    $f.list configure -values [lmap m $threads {
        string cat [dict get $m id] ". " [string range [dict get $m text] 0 49] [expr {[dict get $m data] eq "resolved" ? " (resolved)" : ""}]
    }]
    $f.list current [lsearch $ids $D($w,comment)]
    $f.text configure -state normal
    $f.text delete 1.0 end
    $f.text insert end [lw::commentText $w $D($w,comment)]
    $f.text configure -state disabled
}

proc lw::commentAction {w action} {
    variable D
    set id [list n $D($w,comment)]
    switch -- $action {
        reply {
            if {[string trim $D($w,commentReply)] eq ""} { bell; return }
            if {[lw::command $w [lw::op replyComment id $id text [list s $D($w,commentReply)]]]} { set D($w,commentReply) "" }
        }
        resolve {
            set resolved 0
            foreach m [lw::commentThreads $w] { if {[dict get $m id] == $D($w,comment)} { set resolved [expr {[dict get $m data] eq "resolved"}] } }
            lw::command $w [lw::op resolveComment id $id resolved [list b [expr {!$resolved}]]]
        }
        delete { lw::command $w [lw::op removeComment id $id] }
    }
    lw::refreshComments $w
}

proc lw::mailMerge {w {input ""} {parent ""}} {
    if {$input eq ""} { set input [tk_getOpenFile -parent $w -title "Choose a JSON array of records, such as \[{\"Name\":\"Ada\"}\]" -filetypes {{JSON {.json}}}] }
    if {$input eq ""} return
    if {[catch {
        set records [lw::jsonLine [lw::readBounded $input 1000000 merge-input]]
        if {![string match {\[*} [string trim $records]]} { error "Choose a JSON array of records." }
        lw::call $w [lw::op mailMerge records [list r $records]] 0
        set files [lw_json_items [lw_json_raw $::lw::D($w,line) files]]
    } message options]} { lw::showError $message $options; return }
    if {$parent eq ""} { set parent [tk_chooseDirectory -parent $w -title "Choose a parent folder for the merged documents" -mustexist 1] }
    if {$parent eq ""} return
    set name "Merge-[clock format [clock seconds] -format %Y%m%d-%H%M%S]-[pid]-[incr ::lw::serial]"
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
    if {!$::lw::testing} { tk_messageBox -parent $w -title LeanWrite -message "Mail merge finished" -detail "[llength $files] documents in [file join $parent $name]" }
    return [file join $parent $name]
}

# ---------------------------------------------------------------------------------
# Find and replace

proc lw::showFind {w} {
    variable D
    set f $w.find
    if {[winfo exists $f]} { wm deiconify $f; raise $f; focus $f.body.query; return }
    toplevel $f
    wm title $f "Find and Replace"
    wm transient $f $w
    wm resizable $f 1 0
    foreach {key value} {query "" replacement "" case 1 whole 0 wild 0} {
        if {![info exists D($w,find,$key)]} { set D($w,find,$key) $value }
    }
    set D($w,find,status) "Wraps at the end of the document. Wildcards: ? is any one character, * any run of characters."
    ttk::frame $f.body -padding 12
    ttk::label $f.body.l1 -text Find
    ttk::entry $f.body.query -textvariable ::lw::D($w,find,query) -width 50
    ttk::label $f.body.l2 -text Replace
    ttk::entry $f.body.replacement -textvariable ::lw::D($w,find,replacement) -width 50
    ttk::frame $f.body.options
    foreach {name label} {case "Match case" whole "Whole words" wild "Wildcards (? and *)"} {
        ttk::checkbutton $f.body.options.$name -text $label -variable ::lw::D($w,find,$name)
        pack $f.body.options.$name -side left -padx {0 14}
    }
    ttk::frame $f.body.buttons
    foreach {name label action} {previous Previous {lw::find $w 1} next Next {lw::find $w 0} one Replace {lw::replaceMatch $w} all {Replace All} {lw::replaceAll $w}} {
        ttk::button $f.body.buttons.$name -text $label -command [string map [list \$w $w] $action]
        pack $f.body.buttons.$name -side left -padx 3
    }
    ttk::label $f.body.status -textvariable ::lw::D($w,find,status) -foreground #555
    grid $f.body.l1 $f.body.query -sticky we -pady 3
    grid $f.body.l2 $f.body.replacement -sticky we -pady 3
    grid x $f.body.options -sticky w
    grid x $f.body.buttons -sticky w -pady 6
    grid $f.body.status - -sticky w
    grid columnconfigure $f.body 1 -weight 1
    pack $f.body -fill both -expand 1
    bind $f.body.query <Return> [list lw::find $w 0]
    bind $f <Escape> [list wm withdraw $f]
    wm protocol $f WM_DELETE_WINDOW [list wm withdraw $f]
    focus $f.body.query
}

proc lw::useSelectionForFind {w} {
    lw::syncSelection $w
    set a [lw::state $w first]
    set b [lw::state $w last]
    if {$a == $b || $b - $a > 1000} { bell; return }
    lw::showFind $w
    set ::lw::D($w,find,query) [string range [lw::documentText $w] $a $b-1]
}

proc lw::canSearch {w} {
    variable D
    if {![info exists D($w,find,query)] || $D($w,find,query) eq ""} { lw::showFind $w; return 0 }
    lw::syncSelection $w
    return 1
}

# With Whole Words or Wildcards on, the engine's pattern search; otherwise the plain one.
proc lw::searchRequest {w plain args} {
    variable D
    set fields [list query [list s $D($w,find,query)] caseSensitive [list b $D($w,find,case)] {*}$args]
    if {!$D($w,find,whole) && !$D($w,find,wild)} { return [lw::op $plain {*}$fields] }
    return [lw::op ${plain}With {*}$fields wholeWords [list b $D($w,find,whole)] wildcards [list b $D($w,find,wild)]]
}

proc lw::find {w backwards} {
    variable D
    if {![lw::canSearch $w]} return
    if {[lw::command $w [lw::searchRequest $w find backwards [list b $backwards]]]} {
        set s $D($w,reply)
        set D($w,find,status) [expr {[dict get $s found]
            ? "[dict get $s matchCount] matches — selected the [expr {$backwards ? "previous" : "next"}] match."
            : "No matches."}]
    }
}

proc lw::replaceMatch {w} {
    variable D
    if {![lw::canSearch $w]} return
    if {[lw::command $w [lw::searchRequest $w replaceMatch replacement [list s $D($w,find,replacement)]]]} {
        set D($w,find,status) [expr {[dict get $D($w,reply) replaced] ? "Replaced the selected match. Use Next to continue." : "Select a match with Next before replacing."}]
    }
}

proc lw::replaceAll {w} {
    variable D
    if {![lw::canSearch $w]} return
    if {[lw::command $w [lw::searchRequest $w replaceAll replacement [list s $D($w,find,replacement)]]]} {
        set D($w,find,status) "Replaced [dict get $D($w,reply) replaced] matches. Undo restores them together."
    }
}

# ---------------------------------------------------------------------------------
# A small modal form: returns the entered values, or "" when cancelled.
# choices: {index list ...} makes field <index> a read-only choice.

proc lw::ask {w title message labels values {choices {}}} {
    variable D
    if {$::lw::testing} { return [lw::nextAnswer] }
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
    catch {tkwait visibility $f; grab $f}
    vwait ::lw::D($w,ask,result)
    set result {}
    for {set j 0} {$j < $i} {incr j} { lappend result $D($w,ask,$j) }
    set ok [expr {$D($w,ask,result) eq "ok"}]
    destroy $f
    if {[winfo exists $w.text]} { focus $w.text }
    return [expr {$ok ? $result : ""}]
}

# ---------------------------------------------------------------------------------
# The Preferences window

proc lw::showPreferences {args} {
    set f .prefs
    if {![winfo exists $f]} {
        toplevel $f
        wm title $f Preferences
        wm resizable $f 0 0
        ttk::frame $f.b -padding 16
        pack $f.b
        ttk::checkbutton $f.b.private -text "Private mode" -variable ::lw::Pref(privateMode) -command {lw::togglePreference privateMode}
        ttk::label $f.b.privateNote -wraplength 420 -foreground #555 -justify left -text "When Private mode is on, document content leaves LeanWrite only when you save. Copy and Cut go to a buffer inside LeanWrite, so the text can be pasted into this or another open LeanWrite window but not into other programs. Recovery copies, the Open Recent list, the middle-button selection and opening web links are switched off."
        ttk::checkbutton $f.b.recovery -text "Write local recovery copies every 10 seconds (this session)" \
            -variable ::lw::Pref(recoveryEnabled) -command {lw::setRecoveryEnabled $::lw::Pref(recoveryEnabled)}
        ttk::checkbutton $f.b.spelling -text "Check spelling" -variable ::lw::Pref(checkSpelling) -command {lw::togglePreference checkSpelling}
        ttk::label $f.b.spellingNote -foreground #555 -text "Uses the checker built into LeanWrite. No text is sent to any other program."
        ttk::separator $f.b.rule
        ttk::label $f.b.heading -text "New documents"
        ttk::frame $f.b.new
        ttk::label $f.b.new.l1 -text Font
        ttk::combobox $f.b.new.font -textvariable ::lw::Pref(font) -values [lw::families] -width 24
        ttk::label $f.b.new.l2 -text Size
        ttk::entry $f.b.new.size -textvariable ::lw::Pref(size) -width 6
        ttk::label $f.b.new.l3 -text Paper
        ttk::combobox $f.b.new.paper -textvariable ::lw::Pref(paper) -state readonly -width 24
        grid $f.b.new.l1 $f.b.new.font $f.b.new.l2 $f.b.new.size -sticky w -padx 4 -pady 3
        grid $f.b.new.l3 $f.b.new.paper -sticky w -padx 4 -pady 3
        ttk::frame $f.b.margins
        ttk::label $f.b.margins.l -text "Margins (points)"
        pack $f.b.margins.l -side left -padx 4
        foreach side {top bottom left right} {
            ttk::label $f.b.margins.l$side -text [string totitle $side]
            ttk::entry $f.b.margins.$side -textvariable ::lw::Pref($side) -width 5
            pack $f.b.margins.l$side $f.b.margins.$side -side left -padx 3
        }
        ttk::button $f.b.apply -text "Use for New Documents" -command lw::applyDefaults
        pack $f.b.private $f.b.privateNote $f.b.recovery $f.b.spelling $f.b.spellingNote -side top -anchor w -pady 2
        pack $f.b.rule -side top -fill x -pady 8
        pack $f.b.heading $f.b.new $f.b.margins -side top -anchor w -pady 2
        pack $f.b.apply -side top -anchor e -pady {8 0}
        bind $f <Escape> [list destroy $f]
    }
    lw::refreshPreferencesWindow
    raise $f
    focus $f
}

proc lw::refreshPreferencesWindow {} {
    variable Pref
    foreach key {privateMode checkSpelling smartQuotes smartDashes} { set Pref($key) [lw::pref $key] }
    if {![winfo exists .prefs]} return
    set Pref(recoveryEnabled) $::lw::recoveryEnabled
    .prefs.b.recovery configure -state [expr {[lw::privateMode] ? "disabled" : "normal"}]
    set page [lw::pref defaultPage]
    set Pref(font) [lw::pref defaultFont]
    set Pref(size) [format %g [expr {[lw::pref defaultSize] / 2.0}]]
    foreach side {top bottom left right} { set Pref($side) [dict get $page $side] }
    set names {}
    set Pref(paper) ""
    foreach {name width height} $::lw::papers {
        lappend names $name
        if {$width == [dict get $page width] && $height == [dict get $page height]} { set Pref(paper) $name }
    }
    if {$Pref(paper) eq ""} {
        set Pref(paper) "Custom ([dict get $page width] × [dict get $page height] pt)"
        lappend names $Pref(paper)
    }
    .prefs.b.new.paper configure -values $names
}

proc lw::applyDefaults {} {
    variable Pref
    set page [lw_json_raw $::lw::prefsJson defaultPage]
    set old [lw::pref defaultPage]
    set valid [expr {[string is double -strict $Pref(size)] && $Pref(size) >= 1 && $Pref(size) <= 200}]
    set fields {}
    foreach {name width height} $::lw::papers {
        if {$name eq $Pref(paper)} { dict set old width $width; dict set old height $height }
    }
    foreach side {top bottom left right} {
        if {![string is digit -strict $Pref($side)] || [string length $Pref($side)] > 4} { set valid 0 } else { dict set old $side [scan $Pref($side) %d] }
    }
    if {$valid} {
        foreach key {width height left right top bottom} { lappend fields $key [list n [dict get $old $key]] }
        foreach key {header footer} { lappend fields $key [list s [dict get $old $key]] }
        lappend fields numbers [list b [dict get $old numbers]] tabs [list r [lw_json_raw $page tabs]]
        # The engine checks the values again and refuses ones a document could not use.
        set valid [expr {![catch {lw::setPreferences defaultFont [list s [string trim $Pref(font)]] \
            defaultSize [list n [expr {round($Pref(size) * 2)}]] defaultPage [list r [lw::obj {*}$fields]]}]}]
    }
    if {$valid} { return 1 }
    lw::refreshPreferencesWindow
    lw::showError "These settings cannot be used for new documents. Enter a font name, a size from 1 to 200 points, and whole-point margins that leave at least 72 points for text in each direction."
    return 0
}

# ---------------------------------------------------------------------------------
# Windows, menus and the toolbar

proc lw::families {} { return [lsort -dictionary -unique [concat [font families] {Helvetica Times Courier}]] }

proc lw::guiInit {} {
    # Tk creates its ttk widget commands in the namespace it is started from. Start it in the
    # global one, where Tk's own dialogs and combobox lists look for ttk::frame and the rest.
    try {
        uplevel #0 lw_tk_init
        # Do not accept Tcl commands from other programs on the display.
        if {[info commands ::send] ne ""} { rename ::send {} }
    } trap {TK NO_DISPLAY} {message} - trap {TK DISPLAY CONNECT} {message} {
        puts stderr "LeanWrite needs a graphical desktop: [regsub -all {[\r\n]} $message { }]"
        exit 1
    }
    # Errors in event handlers: LeanWrite's own alert rather than Tk's "Application Error"
    # dialog. The self-tests keep their own handler, which stops the test.
    if {!$::lw::testing} { interp bgerror {} [list apply {{message options} { lw::showError $message $options }}] }
    set ::lw::gui 1
    wm withdraw .
    lw::installTextHooks
    catch {ttk::style theme use [expr {$::lw::windows ? "vista" : "clam"}]}
    option add *tearOff 0
    foreach {name option} {Bold {-weight bold} Italic {-slant italic} Underline {-underline 1} Strike {-overstrike 1}} {
        font create LW${name}UI {*}[font actual TkDefaultFont] {*}$option
        ttk::style configure LW$name.Toolbutton -font LW${name}UI -anchor center
    }
    lw::bindShortcuts LWDoc
    set top {[winfo toplevel %W]}
    foreach {event action} {
        <<Copy>> {lw::copy TOP}             <<Cut>> {lw::copy TOP 1}
        <<Paste>> {lw::paste TOP}           <<PasteSelection>> {lw::pastePrimary TOP %x %y}
        <<Undo>> {lw::undo TOP}             <<Redo>> {lw::redo TOP}
        <<SelectAll>> {lw::selectAll TOP}
        <BackSpace> {lw::erase TOP 0}       <Delete> {lw::erase TOP 1}
        <Shift-Tab> {lw::backTab TOP}       <<PrevWindow>> {lw::backTab TOP}
        <<PrevChar>> {lw::step TOP -1 0}    <<SelectPrevChar>> {lw::step TOP -1 1}
        <<NextChar>> {lw::step TOP 1 0}     <<SelectNextChar>> {lw::step TOP 1 1}
        <<PrevWord>> {lw::previousWord TOP 0} <<SelectPrevWord>> {lw::previousWord TOP 1}
    } { bind LWDoc $event "[string map [list TOP $top] $action]; break" }
    bind LWDoc <Button-3> {lw::contextMenu [winfo toplevel %W] %X %Y @%x,%y}
    foreach event {<KeyRelease> <ButtonRelease-1> <<Selection>>} {
        bind LWDoc $event {after idle [list lw::syncSelection [winfo toplevel %W]]}
    }
    lw::loadSettings
    lw::refreshPreferencesWindow
}

# Shortcuts: Control on Linux and Windows (the Mac app uses Command). None of them needs a
# character that is typed with AltGr on European keyboards, which Windows reports as
# Control-Alt.
proc lw::shortcutTable {} {
    return {
        <Control-n> lw::newWindow       <Control-o> lw::openDialog
        <Control-s> lw::save            <Control-S> lw::saveAs
        <Control-w> lw::closeDoc        <Control-q> lw::quit
        <Control-z> lw::undo            <Control-Z> lw::redo           <Control-y> lw::redo
        <Control-b> {lw::fmt %w bold}   <Control-i> {lw::fmt %w italic} <Control-u> {lw::fmt %w underline}
        <Control-X> {lw::fmt %w strike}
        <Control-period> {lw::position %w 1}  <Control-comma> {lw::position %w 2}
        <Control-greater> {lw::resize %w 1}   <Control-less> {lw::resize %w 0}
        <Control-space> lw::clearFormatting
        <Control-l> {lw::align %w left} <Control-e> {lw::align %w center}
        <Control-r> {lw::align %w right} <Control-j> {lw::align %w justify}
        <Control-m> {lw::shiftIndent %w 720}  <Control-M> {lw::shiftIndent %w -720}
        <Control-Key-0> {lw::paragraphStyle %w Body}
        <Control-Key-1> {lw::paragraphStyle %w {Heading 1}} <Control-Key-2> {lw::paragraphStyle %w {Heading 2}}
        <Control-Key-3> {lw::paragraphStyle %w {Heading 3}} <Control-Key-4> {lw::paragraphStyle %w {Heading 4}}
        <Control-Key-5> {lw::paragraphStyle %w {Heading 5}} <Control-Key-6> {lw::paragraphStyle %w {Heading 6}}
        <Control-C> lw::copyStyle       <Control-P> lw::pasteStyle     <Control-V> {lw::paste %w 1}
        <Control-f> lw::showFind        <Control-g> {lw::find %w 0}     <Control-G> {lw::find %w 1}
        <F3> {lw::find %w 0}            <Shift-F3> {lw::find %w 1}      <Control-E> lw::useSelectionForFind
        <Control-k> {lw::annotate %w link {Link selection (https:// or #bookmark)}}
        <Control-K> {lw::annotate %w comment {Comment on the selection}}
        <Control-equal> {lw::zoomBy %w 1.25}  <Control-plus> {lw::zoomBy %w 1.25}
        <Control-minus> {lw::zoomBy %w 0.8}   <Control-slash> {lw::togglePart %w status}
        <F11> lw::toggleFullScreen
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
    wm geometry $w 1120x760
    wm minsize $w 700 400
    wm protocol $w WM_DELETE_WINDOW [list lw::closeDoc $w]
    catch {wm iconphoto $w -default lw::icon}
    foreach {key value} {updating 1 ruler 0 tools 1 status 1 tracking 0 strike 0 position 0 highlight 0 style Body} { set D($w,ui,$key) $value }
    set D($w,tags) 0
    set D($w,markers) ""
    # Toolbar
    set t $w.tools
    ttk::frame $t -padding {12 8 12 4}
    ttk::combobox $t.style -textvariable ::lw::D($w,ui,style) -values $::lw::paragraphStyles -state readonly -width 10
    bind $t.style <<ComboboxSelected>> [list lw::chosenStyle $w]
    ttk::combobox $t.font -textvariable ::lw::D($w,ui,font) -values [lw::families] -width 18
    bind $t.font <<ComboboxSelected>> [list lw::changeFamily $w]
    bind $t.font <Return> [list lw::changeFamily $w]
    ttk::spinbox $t.size -textvariable ::lw::D($w,ui,size) -from 1 -to 200 -increment 1 -width 5 -command [list lw::changeSize $w]
    bind $t.size <Return> [list lw::changeSize $w]
    pack $t.style $t.font $t.size -side left -padx {0 6}
    foreach k {bold italic underline strike} label {B I U S} {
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
    lw::listMenu [menu $t.lists.m] $w
    ttk::button $t.para -text "Paragraph…" -command [list lw::paragraph $w]
    ttk::button $t.find -text "Find…" -command [list lw::showFind $w]
    pack $t.lists $t.para $t.find -side left -padx {8 0}
    # Document canvas: white in every theme, like the Mac app's.
    canvas $w.ruler -height 24 -highlightthickness 0 -borderwidth 0
    bind $w.ruler <Button-1> [list lw::rulerPress $w %x %y]
    bind $w.ruler <B1-Motion> [list lw::rulerDrag $w %x]
    bind $w.ruler <ButtonRelease-1> [list lw::rulerRelease $w %y]
    ttk::frame $w.body -padding {16 4 16 0}
    text $w.text -wrap word -undo 0 -background white -foreground black -insertbackground black \
        -selectbackground #b5d5ff -selectforeground {} -inactiveselectbackground #d4e3f7 \
        -padx 48 -pady 30 -borderwidth 1 -relief solid -highlightthickness 0 -font {Helvetica 12} \
        -yscrollcommand [list $w.scroll set] -exportselection 0 -tabstyle wordprocessor
    ttk::scrollbar $w.scroll -orient vertical -command [list $w.text yview]
    pack $w.scroll -in $w.body -side right -fill y
    pack $w.text -in $w.body -side left -fill both -expand 1
    ttk::label $w.status -padding {22 6} -foreground #666
    bind $w.status <Button-1> [list lw::countMenu $w %X %Y]
    lw::packParts $w
    set real ::lw::tk$w.text
    rename $w.text $real
    interp alias {} $w.text {} lw::proxy $w
    set ::lw::Doc($w.text) $w
    bindtags $w.text [list $w.text LWDoc Text $w all]
    selection handle -selection PRIMARY -type UTF8_STRING $w.text [list lw::primarySelection $w]
    selection handle -selection PRIMARY $w.text [list lw::primarySelection $w]
    bind $w.text <Configure> [list after idle [list lw::resized $w]]
    $real tag configure link -foreground #1a55c4 -underline 1
    $real tag bind link <Enter> [list $real configure -cursor hand2]
    $real tag bind link <Leave> [list $real configure -cursor xterm]
    $real tag bind link <ButtonPress-1> [list set ::lw::D($w,pressed) %x,%y]
    $real tag bind link <ButtonRelease-1> "if {\[info exists ::lw::D($w,pressed)\] && \$::lw::D($w,pressed) eq {%x,%y}} {after idle {lw::followLink $w @%x,%y}}"
    $real tag configure comment -background #fff2a6
    $real tag configure resolved -background #f4f1e2
    $real tag configure footnote -offset 3p
    $real tag configure table -lmargin2 40p
    $real tag configure mark -underline 0 -overstrike 0 -background {}
    $real tag configure gutter -foreground #8a94a6 -font [lw::gutterFont $w] -offset 0
    $real tag configure revision -background #ccffcc
    $real tag configure misspelled -underline 1 -underlinefg #d01f1f
    $real tag configure pagebreak -foreground #999999 -background #eeeeee
    $w configure -menu [lw::buildMenus $w]
    set D($w,ui,updating) 0
    set D($w,built) 1
}

proc lw::packParts {w} {
    variable D
    foreach part {tools ruler status body} { pack forget $w.$part }
    if {$D($w,ui,tools)} { pack $w.tools -side top -fill x }
    if {$D($w,ui,ruler)} { pack $w.ruler -side top -fill x }
    if {$D($w,ui,status)} { pack $w.status -side bottom -fill x }
    pack $w.body -side top -fill both -expand 1
}
proc lw::togglePart {w part} {
    variable D
    set D($w,ui,$part) [expr {!$D($w,ui,$part)}]
    lw::packParts $w
    if {$D($w,ui,ruler)} { after idle [list lw::resized $w] }
}
proc lw::resized {w} { variable D; if {[info exists D($w,built)] && $D($w,ui,ruler)} { lw::drawRuler $w } }

proc lw::setZoom {w zoom} {
    variable D
    set zoom [expr {max(0.5, min(4.0, $zoom))}]
    if {abs($zoom - 1) < 0.01} { set zoom 1.0 }
    set D($w,zoom) $zoom
    ::lw::tk$w.text tag configure gutter -font [lw::gutterFont $w]
    lw::dropStyles $w
    lw::render $w
}
proc lw::zoomBy {w factor} { lw::setZoom $w [expr {[lw::zoom $w] * $factor}] }
proc lw::toggleFullScreen {w} { wm attributes $w -fullscreen [expr {![wm attributes $w -fullscreen]}] }

proc lw::chosenStyle {w} {
    variable D
    set name $D($w,ui,style)
    lw::paragraphStyle $w $name
}

proc lw::listMenu {m w} {
    $m add command -label "Bulleted List" -command [list lw::makeList $w bullet]
    $m add command -label "Numbered List" -command [list lw::makeList $w number]
    $m add command -label "Remove List" -command [list lw::makeList $w none]
    $m add separator
    $m add command -label "Increase List Level" -command [list lw::makeList $w deeper]
    $m add command -label "Decrease List Level" -command [list lw::makeList $w shallower]
}

# The highlight colours as radio items; they also name the table cell backgrounds.
proc lw::colorMenu {m w variable command} {
    set i 0
    foreach name $::lw::highlightNames {
        set options [expr {$variable ne "" ? [list radiobutton -variable $variable -value $i] : "command"}]
        $m add {*}$options -label $name -command [string map [list %v $i] $command]
        if {$i} { $m entryconfigure end -background [lindex $::lw::highlightColors $i] -foreground black }
        incr i
    }
}

proc lw::buildMenus {w} {
    set m $w.menu
    menu $m
    foreach {name label} {file File edit Edit view View format Format table Table insert Insert review Review window Window help Help} {
        menu $m.$name
        $m add cascade -label $label -menu $m.$name -underline 0
    }
    set f $m.file
    $f add command -label New -accelerator Ctrl+N -command lw::newWindow
    $f add command -label "New from Template…" -command [list lw::newFromTemplate $w]
    $f add command -label "Open…" -accelerator Ctrl+O -command [list lw::openDialog $w]
    menu $f.recent -postcommand [list lw::recentMenu $f.recent]
    $f add cascade -label "Open Recent" -menu $f.recent
    $f add separator
    $f add command -label Save -accelerator Ctrl+S -command [list lw::save $w]
    $f add command -label "Save As…" -accelerator Ctrl+Shift+S -command [list lw::saveAs $w]
    $f add command -label Duplicate -command [list lw::duplicate $w]
    $f add command -label "Revert to Saved" -command [list lw::revert $w]
    $f add command -label "Save All" -command lw::saveAll
    $f add command -label Close -accelerator Ctrl+W -command [list lw::closeDoc $w]
    $f add separator
    $f add command -label "Mail Merge from JSON…" -command [list lw::mailMerge $w]
    $f add command -label "Page Layout…" -command [list lw::pageLayout $w]
    $f add separator
    $f add command -label "Preferences…" -command lw::showPreferences
    $f add separator
    $f add command -label Quit -accelerator Ctrl+Q -command lw::quit
    set e $m.edit
    $e add command -label Undo -accelerator Ctrl+Z -command [list lw::undo $w]
    $e add command -label Redo -accelerator Ctrl+Shift+Z -command [list lw::redo $w]
    $e add separator
    $e add command -label Cut -accelerator Ctrl+X -command [list lw::copy $w 1]
    $e add command -label Copy -accelerator Ctrl+C -command [list lw::copy $w]
    $e add command -label Paste -accelerator Ctrl+V -command [list lw::paste $w]
    $e add command -label "Paste and Match Style" -accelerator Ctrl+Shift+V -command [list lw::paste $w 1]
    $e add command -label "Select All" -accelerator Ctrl+A -command [list lw::selectAll $w]
    $e add separator
    $e add command -label "Find and Replace…" -accelerator Ctrl+F -command [list lw::showFind $w]
    $e add command -label "Find Next" -accelerator Ctrl+G -command [list lw::find $w 0]
    $e add command -label "Find Previous" -accelerator Ctrl+Shift+G -command [list lw::find $w 1]
    $e add command -label "Use Selection for Find" -accelerator Ctrl+Shift+E -command [list lw::useSelectionForFind $w]
    $e add separator
    $e add checkbutton -label "Smart Quotes" -variable ::lw::Pref(smartQuotes) -command {lw::togglePreference smartQuotes}
    $e add checkbutton -label "Smart Dashes" -variable ::lw::Pref(smartDashes) -command {lw::togglePreference smartDashes}
    $e configure -postcommand [list lw::editMenuState $w $e]
    set v $m.view
    $v add command -label "Zoom In" -accelerator Ctrl++ -command [list lw::zoomBy $w 1.25]
    $v add command -label "Zoom Out" -accelerator Ctrl+- -command [list lw::zoomBy $w 0.8]
    $v add command -label "Actual Size" -command [list lw::setZoom $w 1.0]
    $v add separator
    foreach {part label key} {ruler Ruler "" tools Toolbar "" status "Status Bar" Ctrl+/} {
        # togglePart flips the variable itself, so this one only follows it.
        $v add command -label "Show or Hide $label" -accelerator $key -command [list lw::togglePart $w $part]
    }
    $v add separator
    $v add command -label "Full Screen" -accelerator F11 -command [list lw::toggleFullScreen $w]
    set o $m.format
    foreach {kind label key} {bold Bold Ctrl+B italic Italic Ctrl+I underline Underline Ctrl+U strike Strikethrough Ctrl+Shift+X} {
        $o add checkbutton -label $label -accelerator $key -variable ::lw::D($w,ui,$kind) -command [list lw::fmt $w $kind]
    }
    $o add checkbutton -label Superscript -accelerator Ctrl+. -variable ::lw::D($w,ui,position) -onvalue 1 -offvalue 0 -command [list lw::position $w 1]
    $o add checkbutton -label Subscript -accelerator Ctrl+, -variable ::lw::D($w,ui,position) -onvalue 2 -offvalue 0 -command [list lw::position $w 2]
    menu $o.highlight
    lw::colorMenu $o.highlight $w ::lw::D($w,ui,highlight) [list lw::highlight $w %v]
    $o add cascade -label Highlight -menu $o.highlight
    $o add command -label Bigger -accelerator Ctrl+> -command [list lw::resize $w 1]
    $o add command -label Smaller -accelerator Ctrl+< -command [list lw::resize $w 0]
    $o add command -label "Clear Formatting" -accelerator Ctrl+Space -command [list lw::clearFormatting $w]
    $o add separator
    $o add command -label "Image: Size, Crop, Rotate, Wrap…" -command [list lw::imageSettings $w]
    $o add command -label "Rotate Image Right" -command [list lw::rotateImage $w 90]
    $o add command -label "Rotate Image Left" -command [list lw::rotateImage $w -90]
    $o configure -postcommand [list lw::formatMenuState $w $o]
    $o add separator
    $o add command -label "Text Color…" -command [list lw::chooseColor $w]
    $o add command -label "Automatic Text Color" -command [list lw::automaticColor $w]
    $o add command -label "Paragraph…" -command [list lw::paragraph $w]
    menu $o.align
    foreach {value label key} {left Left Ctrl+L center Center Ctrl+E right Right Ctrl+R justify Justify Ctrl+J} {
        $o.align add radiobutton -label $label -accelerator $key -variable ::lw::D($w,ui,align) -value $value -command [list lw::align $w $value]
    }
    $o add cascade -label Alignment -menu $o.align
    $o add command -label "Increase Indent" -accelerator Ctrl+M -command [list lw::shiftIndent $w 720]
    $o add command -label "Decrease Indent" -accelerator Ctrl+Shift+M -command [list lw::shiftIndent $w -720]
    lw::listMenu [menu $o.lists] $w
    $o add cascade -label Lists -menu $o.lists
    menu $o.styles
    foreach name $::lw::paragraphStyles {
        $o.styles add radiobutton -label $name -variable ::lw::D($w,ui,style) -value $name -command [list lw::paragraphStyle $w $name]
        if {$name ne "Title"} { $o.styles entryconfigure end -accelerator Ctrl+[expr {$name eq "Body" ? 0 : [lindex $name 1]}] }
    }
    $o add cascade -label "Paragraph Style" -menu $o.styles
    $o add command -label "Copy Style" -accelerator Ctrl+Shift+C -command [list lw::copyStyle $w]
    $o add command -label "Paste Style" -accelerator Ctrl+Shift+P -command [list lw::pasteStyle $w]
    $o add separator
    $o add command -label "Define Named Style…" -command [list lw::defineStyle $w]
    $o add command -label "Apply Named Style…" -command [list lw::applyStyle $w]
    set t $m.table
    $t add command -label "Insert Table…" -command [list lw::table $w]
    $t add separator
    foreach {label action} {"Insert Row Above" rowAbove "Insert Row Below" rowBelow "Insert Column Left" columnLeft "Insert Column Right" columnRight
                            - - "Delete Row" deleteRow "Delete Column" deleteColumn "Delete Table" deleteTable - - "Merge Cell with Next" merge "Split Merged Cell" split} {
        if {$label eq "-"} { $t add separator } else { $t add command -label $label -command [list lw::tableAction $w $action] }
    }
    $t add separator
    foreach {label key} {"Header Rows…" header "Column Widths…" widths "Borders…" border} {
        $t add command -label $label -command [list lw::tableSetting $w $key]
    }
    menu $t.color
    lw::colorMenu $t.color $w "" [list lw::tableAction $w set background {n %v}]
    $t add cascade -label "Cell Background" -menu $t.color
    $t configure -postcommand [list lw::tableMenuState $w $t]
    set i $m.insert
    $i add command -label "Page Break" -accelerator Ctrl+Enter -command [list lw::pageBreak $w]
    $i add command -label "Table…" -command [list lw::table $w]
    $i add command -label "Image…" -command [list lw::insertImage $w]
    $i add command -label "Bookmark…" -command [list lw::annotate $w bookmark "Bookmark the selection"]
    $i add command -label "Link…" -accelerator Ctrl+K -command [list lw::annotate $w link "Link selection (https:// or #bookmark)"]
    $i add command -label "Mark Heading…" -command [list lw::heading $w]
    $i add command -label "Table of Contents" -command [list lw::act $w insertTOC]
    $i add command -label "Cross-reference…" -command [list lw::reference $w]
    $i add command -label "Footnote…" -command [list lw::footnote $w]
    $i add command -label "Endnote…" -command [list lw::annotate $w endnote "Endnote (printed in Notes appendix)"]
    $i add command -label "Navigation Section…" -command [list lw::annotate $w section "Named navigation section"]
    set r $m.review
    $r add command -label "Add Comment…" -accelerator Ctrl+Shift+K -command [list lw::annotate $w comment "Comment on the selection"]
    $r add command -label "Comments: Reply, Resolve…" -command [list lw::showComments $w]
    $r add command -label "Inspect / Remove Annotations…" -command [list lw::inspect $w]
    $r add checkbutton -label "Track Changes" -variable ::lw::D($w,ui,tracking) -command [list lw::toggleTracking $w]
    $r add command -label "Name for Tracked Changes…" -command [list lw::reviewerName $w]
    $r add command -label "Accept / Reject Next Change…" -command [list lw::reviewChanges $w]
    $r add checkbutton -label "Check Spelling" -variable ::lw::Pref(checkSpelling) -command {lw::togglePreference checkSpelling}
    $r add command -label "Outline / Go To…" -command [list lw::outline $w]
    $r add command -label "Update Contents and References" -command [list lw::updateFields $w]
    $m.help add command -label "LeanWrite Read Me" -command lw::readMe
    $m.help add command -label "LeanWrite User Guide" -command lw::guide
    $m.help add command -label "About LeanWrite" -command [list lw::about $w]
    return $m
}

proc lw::editMenuState {w e} {
    lw::syncSelection $w
    $e entryconfigure Undo -state [expr {[lw::state $w canUndo] ? "normal" : "disabled"}]
    $e entryconfigure Redo -state [expr {[lw::state $w canRedo] ? "normal" : "disabled"}]
}

# Image commands need an image selected, or one just before the cursor.
proc lw::formatMenuState {w o} {
    set state [expr {[lw::imageAtSelection $w] ne "" ? "normal" : "disabled"}]
    foreach label {"Image: Size, Crop, Rotate, Wrap…" "Rotate Image Right" "Rotate Image Left"} { $o entryconfigure $label -state $state }
}

# Table commands need the cursor in a table.
proc lw::tableMenuState {w t} {
    lw::syncSelection $w
    set state [expr {[lw::currentTable $w] ne "" ? "normal" : "disabled"}]
    for {set i 1} {$i <= [$t index end]} {incr i} { if {[$t type $i] ne "separator"} { $t entryconfigure $i -state $state } }
}

proc lw::recentMenu {m} {
    $m delete 0 end
    if {[lw::privateMode]} { $m add command -label "Not kept while Private mode is on" -state disabled; return }
    set paths [lw::pref recentFiles]
    foreach path $paths { $m add command -label [file tail $path] -command [list lw::openRecent $path] }
    if {[llength $paths]} { $m add separator }
    $m add command -label "Clear Menu" -state [expr {[llength $paths] ? "normal" : "disabled"}] -command {lw::setPreferences recentFiles {r []}}
}

proc lw::openRecent {path} {
    if {[file exists $path]} { lw::openFile $path; return }
    lw::setPreferences recentFiles [list r [lw::stringArray [lsearch -all -inline -not -exact [lw::pref recentFiles] $path]]]
    lw::showError "“[file tail $path]” was not found. It was removed from Open Recent."
}

proc lw::updateWindowMenus {} {
    foreach w $::lw::docs {
        if {![winfo exists $w.menu.window]} continue
        set menu $w.menu.window
        $menu delete 0 end
        foreach other $::lw::docs { $menu add command -label [lw::displayName $other] -command [list lw::show $other] }
    }
}

proc lw::show {w} { wm deiconify $w; raise $w; focus $w.text }

proc lw::contextMenu {w x y index} {
    set real ::lw::tk$w.text
    # A click outside the selection moves the cursor there first.
    set n [lw::count $w $index]
    lassign [lw::widgetSelection $w] a b
    if {$n < $a || $n >= $b} {
        $real tag remove sel 1.0 end
        $real mark set insert [lw::idx $w $n]
    }
    lw::syncSelection $w
    tk_popup [lw::buildContextMenu $w $n] $x $y
}

proc lw::buildContextMenu {w n} {
    set m $w.context
    if {[winfo exists $m]} { destroy $m }
    menu $m
    # Spelling suggestions from the engine's checker, when the click is on a marked word.
    foreach range [lw::state $w misspelled] {
        lassign $range a b
        if {$n < $a || $n >= $b} continue
        set word [string range [lw::documentText $w] $a $b-1]
        set list {}
        catch {set list [dict get [lw::call $w [lw::op suggest word [list s $word]] 0] suggestions]}
        foreach suggestion $list { $m add command -label $suggestion -command [list lw::replace $w $a $b $suggestion] }
        if {![llength $list]} { $m add command -label "No spelling suggestions" -state disabled }
        $m add separator
        break
    }
    $m add command -label Cut -command [list lw::copy $w 1]
    $m add command -label Copy -command [list lw::copy $w]
    $m add command -label Paste -command [list lw::paste $w]
    $m add command -label "Select All" -command [list lw::selectAll $w]
    $m add separator
    menu $m.font
    foreach {kind label} {bold Bold italic Italic underline Underline strike Strikethrough} { $m.font add command -label $label -command [list lw::fmt $w $kind] }
    $m.font add separator
    $m.font add command -label "Text Color…" -command [list lw::chooseColor $w]
    $m.font add command -label "Automatic Text Color" -command [list lw::automaticColor $w]
    $m add cascade -label Font -menu $m.font
    menu $m.paragraph
    foreach {value label} {left "Align Left" center Center right "Align Right" justify Justify} { $m.paragraph add command -label $label -command [list lw::align $w $value] }
    $m.paragraph add separator
    $m.paragraph add command -label "Increase Indent" -command [list lw::shiftIndent $w 720]
    $m.paragraph add command -label "Decrease Indent" -command [list lw::shiftIndent $w -720]
    $m.paragraph add command -label "Paragraph…" -command [list lw::paragraph $w]
    $m add cascade -label Paragraph -menu $m.paragraph
    lw::listMenu [menu $m.list] $w
    $m add cascade -label List -menu $m.list
    $m add separator
    $m add command -label "Link…" -command [list lw::annotate $w link "Link selection (https:// or #bookmark)"]
    $m add command -label "Comment…" -command [list lw::annotate $w comment "Comment on the selection"]
    return $m
}

# ---------------------------------------------------------------------------------
# Opening, saving and closing windows

proc lw::fileTypes {} {
    return {{"LeanWrite can open" {.leanwrite .leanword .lword .rtf .odt .txt .docx}} {"LeanWrite" {.leanwrite .leanword .lword}}
            {"Rich Text" {.rtf}} {"OpenDocument" {.odt}} {"Word" {.docx}} {"Plain text" {.txt}} {"All files" *}}
}

proc lw::openDialog {{w ""}} {
    set paths [tk_getOpenFile -multiple 1 -title "Open" -filetypes [lw::fileTypes] {*}[expr {$w ne "" ? [list -parent $w] : {}}]]
    foreach path $paths { lw::openFile $path }
}

proc lw::openFilesAtStart {paths} {
    # The first file can reuse this window. If it fails, keep the window for the next one.
    if {![llength $::lw::docs]} { lw::newWindow }
    foreach path $paths { lw::openFile $path 1 }
}

proc lw::openFile {path {startup 0}} {
    try {
        return [lw::tryOpenFile $path]
    } on error {message options} {
        set name "“[file tail $path]”"
        if {$startup && [string first $name $message] < 0} { set message "$name\n\n$message" }
        lw::showError $message $options
        return ""
    }
}

proc lw::tryOpenFile {path} {
    variable D
    set path [lw::realPath $path]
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
        return -options $options $message
    }
    set D($w,signature) ""
    lw::render $w
    lw::show $w
    return $w
}

proc lw::newFromTemplate {w {path ""}} {
    if {$path eq ""} { set path [tk_getOpenFile -parent $w -title "New from Template" -filetypes {{LeanWrite {.leanwrite .leanword .lword}}}] }
    if {$path eq ""} return
    if {[catch {set file [lw::jsonLine [lw::readBounded $path $::lw::nativeLimit LeanWrite]]} message]} { lw::showError $message; return }
    set new [lw::newWindow]
    if {$new ne ""} { lw::command $new [lw::op recoverNative file [list r $file]] }
    return $new
}

# The current content in a new, unsaved window.
proc lw::duplicate {w} {
    variable D
    lw::call $w [lw::op exportNative] 0
    set file [lw_json_raw $D($w,line) file]
    set name "[file rootname [lw::displayName $w]] copy"
    set new [lw::newWindow]
    if {$new eq ""} return
    set D($new,untitled) $name
    lw::command $new [lw::op recoverNative file [list r $file]]
    return $new
}

# Read the saved file again. Nothing is written.
proc lw::revert {w} {
    variable D
    if {$D($w,file) eq ""} { bell; return }
    if {[lw::state $w dirty] && ![lw::confirm "Revert to the saved version of “[lw::displayName $w]”?" "Your unsaved changes will be lost. The file on disk is not changed."]} return
    if {[catch {lw::openPath $w $D($w,file)} message options]} { lw::showError $message $options; return }
    lw::render $w
}

# 1 when the document was saved.
proc lw::save {w} {
    variable D
    if {$D($w,file) eq "" || $D($w,format) eq "docx"} { return [lw::saveAs $w] }
    if {[catch {lw::savePath $w $D($w,file)} saved options]} { lw::showError $saved $options; return 0 }
    return $saved
}

proc lw::saveAs {w} {
    variable D
    set initial [expr {$D($w,file) ne "" ? [file tail $D($w,file)] : "$D($w,untitled).leanwrite"}]
    if {$D($w,format) eq "docx"} { set initial "[file rootname $initial].leanwrite" }
    if {$::lw::testing || !$::lw::gui} { set path [lw::nextAnswer] } else { set path [lw::chooseSaveFile $w $initial] }
    if {$path eq ""} { return 0 }
    if {[catch {lw::savePath $w $path 1} saved options]} { lw::showError $saved $options; return 0 }
    return $saved
}

proc lw::chooseSaveFile {w initial} {
    variable D
    # Start in the document's folder, not in the program's working directory.
    set where [expr {$D($w,file) ne "" ? [list -initialdir [file dirname $D($w,file)]] : {}}]
    return [tk_getSaveFile -parent $w -title "Save As" {*}$where -initialfile $initial -defaultextension .leanwrite \
        -filetypes {{"LeanWrite Document" {.leanwrite}} {"OpenDocument / LibreOffice" {.odt}} {"Word copy" {.docx}} {"Rich Text" {.rtf}} {"Plain text" {.txt}}}]
}

proc lw::saveAll {} {
    foreach w $::lw::docs { if {[lw::state $w dirty] && ![lw::save $w]} break }
}

# 1 when the document may be closed (saved, discarded, or unchanged).
proc lw::canClose {w} {
    if {![lw::state $w dirty]} { return 1 }
    lw::show $w
    set choice [tk_dialog $w.confirm LeanWrite "Save changes to “[lw::displayName $w]”?\n\nYour changes will be lost if you discard them." warning 0 Save Cancel Discard]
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

# README.txt: what this version can do, and what only the macOS app has.
proc lw::readMe {} {
    set readme [file join $::lw_resources README.txt]
    if {![file exists $readme]} { lw::showError "README.txt is not installed."; return }
    if {[catch {lw::openOutside [file nativename [file normalize $readme]]} message]} { lw::showError $message }
}

proc lw::guide {} {
    set guide [file join $::lw_resources "LeanWrite User Guide.pdf"]
    if {![file exists $guide]} { lw::showError "The user guide is not installed."; return }
    if {[catch {lw::openOutside [file nativename [file normalize $guide]]} message]} { lw::showError $message }
}

# version.txt, written by the build: LeanWrite's release version, the Lean toolchain and
# the build number, one per line.
proc lw::versions {} {
    return [lrange [split [lw::utf8 [lw::readBounded [file join $::lw_resources version.txt] 1000 version] "The version file"] \n] 0 2]
}

proc lw::about {w} {
    lassign [lw::versions] version lean build
    tk_messageBox -parent $w -title "About LeanWrite" -message "LeanWrite $version (build $build)" -detail \
        "A word processor with a Lean core, compiled through C ($lean).\nEditing, formatting, search, history, document structure, spelling and the RTF, ODT and native file formats are written in Lean.\nThis interface uses Tcl/Tk [info patchlevel]."
}

proc lw::offerRecovery {} {
    foreach path [lw::orphanedCopies] {
        set choice [tk_dialog .recover LeanWrite "An unsaved LeanWrite recovery copy is available.\n\nRecover opens a separate unsaved document. Your original file is not overwritten." questhead 0 Recover "Keep for Later" "Discard Recovery"]
        if {$choice == 0} {
            if {[catch {set file [lw::jsonLine [lw::readBounded $path $::lw::nativeLimit recovery]]} message]} { lw::showError $message; continue }
            set w [lw::newWindow]
            if {$w ne "" && [lw::command $w [lw::op recoverNative file [list r $file]]]} {
                # The copy now belongs to this process.
                set ::lw::D($w,recovery) [lw::recoveryName]
                file rename $path $::lw::D($w,recovery)
            }
        } elseif {$choice == 2} {
            file delete $path
        }
    }
}

# ---------------------------------------------------------------------------------
# Start

proc lw::printAndExit {channel text status} {
    try {
        puts $channel $text
        flush $channel
    } on error {message options} {
        if {!$::lw::windows} { return -options $options $message }
        # A Windows GUI program may have no console.
        set ::argv {}
        set ::argc 0
        uplevel #0 lw_tk_init
        wm withdraw .
        tk_messageBox -title LeanWrite -message $text
    }
    exit $status
}

# Tk takes its own options and -- out of argv. Leave their values to Tk too.
proc lw::commandLine {argv} {
    set mode window
    set argc [llength $argv]
    for {set i 0} {$i < $argc} {incr i} {
        set arg [lindex $argv $i]
        switch -glob -- $arg {
            -- { break }
            -sync {}
            -display - -geometry - -name - -colormap - -visual - -use {
                if {[incr i] == $argc} { return [list stderr "LeanWrite: $arg needs a value. See --help."] }
            }
            --version { return [list stdout "LeanWrite [lindex [lw::versions] 0]"] }
            --help - -h {
                return [list stdout {Usage: LeanWrite [--] [FILE ...]
  --                  Treat all following arguments as file names.
  --version           Show the version.
  --help, -h          Show this help.
  --self-test         Run the checks without a window.
  --gui-self-test     Run the checks in real windows.}]
            }
            --self-test - --gui-self-test { set mode $arg }
            -* {
                set arg [regsub -all {[\r\n]} $arg { }]
                return [list stderr "LeanWrite: unknown option $arg. See --help."]
            }
        }
    }
    return $mode
}

lassign [lw::commandLine $argv] ::lw_mode text
if {$::lw_mode eq "stdout"} { lw::printAndExit stdout $text 0 }
if {$::lw_mode eq "stderr"} { lw::printAndExit stderr $text 2 }
if {$::lw_mode in {--self-test --gui-self-test}} {
    source -encoding utf-8 [file join $::lw_resources selftest.tcl]
    lw::test::run [expr {$::lw_mode eq "--self-test" ? "headless" : "gui"}]
} else {
    lw::guiInit
    set icon [file join $::lw_resources leanwrite.png]
    if {[file exists $icon] && ![catch {image create photo -file $icon} source]} {
        image create photo lw::icon
        lw::icon copy $source -subsample 4 4
        image delete $source
    }
    if {[catch {lw::offerRecovery} message options]} { lw::showError $message $options }
    lw::openFilesAtStart $argv
}
