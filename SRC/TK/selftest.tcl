# The self-tests of the Linux and Windows front end, read by leanwrite.tcl only for
#   LeanWrite --self-test       engine, file, clipboard and preferences code, no window
#   LeanWrite --gui-self-test   the editing paths the keyboard and menus use, in real windows

namespace eval lw::test {
    variable passed 0
    variable direct 0
    variable gif R0lGODlhAQABAIAAAAAAAP///ywAAAAAAQABAAACAUwAOw==
    variable png iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR4nGP4z8DwHwAFAAH/iZk9HQAAAABJRU5ErkJggg==
    # A 64 x 32 JPEG: the left half is red, the right half is blue.
    variable jpeg /9j/4AAQSkZJRgABAQAAAQABAAD/2wBDAAMCAgMCAgMDAwMEAwMEBQgFBQQEBQoHBwYIDAoMDAsKCwsNDhIQDQ4RDgsLEBYQERMUFRUVDA8XGBYUGBIUFRT/2wBDAQMEBAUEBQkFBQkUDQsNFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBT/wAARCAAgAEADAREAAhEBAxEB/8QAFgABAQEAAAAAAAAAAAAAAAAAAAcI/8QAFBABAAAAAAAAAAAAAAAAAAAAAP/EABYBAQEBAAAAAAAAAAAAAAAAAAAJB//EABQRAQAAAAAAAAAAAAAAAAAAAAD/2gAMAwEAAhEDEQA/AM6MMVTAAAQJcZHQAABfUOViwAAECXGR0AAAX1DlYsAABAlxkdAAAF9Q5WLAAAQJcZHQAAB//9k=
}

proc lw::test::check {condition name} {
    variable passed
    if {![uplevel 1 [list expr $condition]]} {
        # Show the values in the failed condition.
        error "FAILED: $name\n[catch {uplevel 1 [list subst $condition]} values; set values]"
    }
    incr passed
    puts "PASS: $name"
}

proc lw::test::refused {script name {pattern *}} {
    variable passed
    if {![catch {uplevel 1 $script} message] || ![string match $pattern $message]} { error "FAILED: $name (got: $message)" }
    incr passed
    puts "PASS: $name"
}

proc lw::test::text {w} { return [lw::documentText $w] }
proc lw::test::put {w text} { lw::call $w [lw::op replace first {n 0} last [list n [lw::state $w characters]] text [list s $text]] }
proc lw::test::pick {w a b} { lw::call $w [lw::op select first [list n $a] last [list n $b]] }
proc lw::test::kinds {w} { return [lmap m [lw::state $w annotations] {dict get $m kind}] }
proc lw::test::styleOf {w n} {
    foreach run [lw::state $w runs] {
        if {$n < [string length [dict get $run text]]} { return [dict get $run style] }
        incr n -[string length [dict get $run text]]
    }
}

# Run the installed program with a time limit in case it waits for a window.
proc lw::test::runCommand {dir expected args} {
    if {$::lw::windows && !$::lw::gui} {
        # Windows has no DISPLAY to unset. Check before starting a GUI program.
        check {[lindex [lw::commandLine $args] 0] in {stdout stderr}} "$args needs no window"
    }
    set name [list LeanWrite {*}$args]
    set out [file join $dir stdout]
    set err [file join $dir stderr]
    set child [exec [info nameofexecutable] {*}$args > $out 2> $err &]
    for {set i 0} {$i < 500} {incr i} {
        set status [dict get [::tcl::process status $child] $child]
        if {$status ne ""} break
        after 20
    }
    if {$status eq ""} {
        if {$::lw::windows} { exec taskkill /F /PID $child } else { exec kill -KILL $child }
        error "$name timed out"
    }
    check {$status eq "0" ? $expected == 0 : [lindex $status 2] eq [list CHILDSTATUS $child $expected]} "$name exits with $expected"
    set f [open $out]; set stdout [read $f]; close $f
    set f [open $err]; set stderr [read $f]; close $f
    check {$expected == 0 ? $stderr eq "" : $stdout eq ""} "$name writes to the right channel"
    return [expr {$expected == 0 ? $stdout : $stderr}]
}

proc lw::test::fileChecks {dir} {
    set path [lw::realPath [file join $dir private.txt]]
    set original "\xef\xbb\xbfone\r\ntwo\r\n"
    lw::writeAtomic $path $original
    lw::newDoc plain
    lw::openPath plain $path
    if {!$::lw::windows} {
        file attributes $path -permissions 0o600
        lw::writeAtomic $path.bak old
        file attributes $path.bak -permissions 0o644
    }
    lw::save plain
    check {[lw::readBounded $path 100 text] eq $original} "opening and saving text keeps CRLF and the byte-order mark"
    if {$::lw::windows} {
        file attributes $path -readonly 1
    } else {
        check {([file attributes $path -permissions] & 0o777) == 0o600 &&
               ([file attributes $path.bak -permissions] & 0o777) == 0o600} "save keeps both the document and an older backup private"
        file delete $path.bak
        file attributes $path -permissions 0o640
        lw::save plain
        check {([file attributes $path -permissions] & 0o777) == 0o640 &&
               ([file attributes $path.bak -permissions] & 0o777) == 0o640} "a new backup shares the document's permissions"
        file attributes $path -permissions 0o444
    }
    file delete $path.bak
    if {![file writable $path]} {
        put plain "three\nfour"
        set ::lw::answers {cancel}
        check {![lw::save plain] && [lw::state plain dirty]} "Cancel on a read-only file keeps unsaved changes"
        set ::lw::answers [list $path]
        refused {lw::saveAs plain} "Save As refuses a read-only file" "“private.txt” is read-only."
        set copy [file join $dir copy.txt]
        set ::lw::answers [list saveas $copy]
        check {[lw::save plain] && [lw::readBounded $copy 100 text] eq "three\r\nfour"} "Save As from a read-only file keeps CRLF"
        check {![file exists $path.bak] && [lw::readBounded $path 100 text] eq $original} "no write or backup of a read-only file"
    } else {
        puts "NOTE: this user can write a read-only file"
    }
    if {$::lw::windows} { file attributes $path -readonly 0 }
    file delete $path
    refused {lw::openPath plain $path} "a missing file is named" "“private.txt” was not found."
    refused {lw::readBounded $dir 100 text} "a folder is refused" "Expected a single document file."
    check {$path in [lw::pref recentFiles]} "the missing file is still in Open Recent"
    refused {lw::openRecent $path} "Open Recent explains the removal" "“private.txt” was not found. It was removed from Open Recent."
    check {$path ni [lw::pref recentFiles]} "the missing file leaves Open Recent"
    lw::freeDoc plain
}

proc lw::test::startup {dir} {
    unset -nocomplain ::env(DISPLAY)
    set version [runCommand $dir 0 --version]
    check {$version eq "LeanWrite [lindex [lw::versions] 0]\n"} "--version shows the release name"
    set help [runCommand $dir 0 --help]
    check {[string match "*FILE*--version*--help*--self-test*--gui-self-test*" $help]} "--help lists files and options"
    set short [runCommand $dir 0 -h]
    check {$short eq $help} "-h gives the same help"
    set error [runCommand $dir 2 --bogus]
    check {[regexp {^[^\n]*--bogus[^\n]*--help[^\n]*\n$} $error]} "an unknown option gets one line of help"
    if {!$::lw::windows} {
        set error [runCommand $dir 1]
        check {$error eq "LeanWrite needs a graphical desktop: no display name and no \$DISPLAY environment variable\n"} "no stack trace without a display"
        set files [runCommand $dir 1 -- --version -display invalid]
        check {$files eq $error} "options after -- are file names"
        set error [runCommand $dir 1 -sync -name --help -display invalid]
        check {$error eq "LeanWrite needs a graphical desktop: couldn't connect to display \"invalid\"\n"} "Tk gets its options and their values"
    }
    set f [open [file join $::lw_resources leanwrite.png] rb]
    set header [read $f 24]
    close $f
    binary scan $header x16II width height
    check {$width == 512 && $height == 512} "the installed icon is 512 by 512"
}

# Engine protocol through this front end's request, file, clipboard and recovery code.
proc lw::test::headless {dir} {
    variable png
    startup $dir
    lw::loadSettings
    check {[lw::pref checkSpelling] && ![lw::privateMode]} "default preferences come from the engine"
    fileChecks $dir
    set w doc1
    lw::newDoc $w
    check {[lw::state $w characters] == 0 && ![lw::state $w dirty]} "new document is empty and clean"
    lw::call $w [lw::op replace first {n 0} last {n 0} text [list s "Hello wörld 😀\nSecond line"]]
    check {[text $w] eq "Hello wörld 😀\nSecond line"} "Unicode text round-trips through JSON (emoji is one character)"
    check {[lw::state $w characters] == 25 && [lw::state $w dirty]} "characters are Unicode scalar values"
    pick $w 0 5
    lw::command $w [lw::op format kind {s bold}]
    set runs [lw::state $w runs]
    check {[llength $runs] == 2 && [dict get [lindex $runs 0] style bold] && [dict get [lindex $runs 0] text] eq "Hello"} "bold applies to the selection only"
    lw::command $w [lw::op setStyle font {s {Times New Roman}} size {n 36} color {s #cc2233} strike {b 1} position {n 1} highlight {n 2}]
    set style [styleOf $w 0]
    check {[dict get $style size] == 36 && [dict get $style strike] && [dict get $style position] == 1 && [dict get $style highlight] == 2} "inline style, strikethrough, superscript, highlight"
    lw::command $w [lw::op paragraph alignment {s center} spaceAfter {n 120}]
    check {[dict get [styleOf $w 0] alignment] eq "center"} "paragraph alignment"
    foreach i {1 2 3} { lw::call $w [lw::op undo] }
    check {![dict get [styleOf $w 0] bold]} "undo restores earlier snapshots"
    lw::call $w [lw::op redo]
    check {[dict get [styleOf $w 0] bold]} "redo"
    array set ::lw::D [list $w,find,query line $w,find,case 1 $w,find,whole 0 $w,find,wild 0]
    lw::command $w [lw::searchRequest $w find backwards {b 0}]
    check {[lw::state $w found] && [lw::state $w matchCount] == 1 && [lw::state $w first] == 21} "find selects the match"
    array set ::lw::D [list $w,find,query "S*d" $w,find,wild 1]
    lw::command $w [lw::searchRequest $w find backwards {b 0}]
    check {[lw::state $w first] == 14 && [lw::state $w last] == 20} "find with wildcards"
    array set ::lw::D [list $w,find,query lin $w,find,wild 0 $w,find,whole 1]
    lw::command $w [lw::searchRequest $w find backwards {b 0}]
    check {![lw::state $w found]} "whole words"
    lw::call $w [lw::op replaceAll query {s o} replacement {s 0} caseSensitive {b 1}]
    check {[lw::state $w replaced] == 2 && [string first 0 [text $w]] > 0} "replace all"
    refused {lw::call $w [lw::op find query {s {}}]} "engine refusals reach the front end as errors"
    # Spelling, smart quotes and dashes
    lw::newDoc spelling
    put spelling "We recieve mail"
    check {[lw::state spelling misspelled] eq {{3 10}}} "the engine's spelling checker has the word list"
    check {"receive" in [dict get [lw::call spelling [lw::op suggest word {s recieve}] 0] suggestions]} "spelling suggestions"
    lw::freeDoc spelling
    lw::setPreferences smartQuotes {b 1} smartDashes {b 1}
    lw::newDoc quotes
    foreach c [split "\"a\"--" ""] { set n [lw::state quotes characters]; lw::call quotes [lw::op type first [list n $n] last [list n $n] text [list s $c]] }
    check {[text quotes] eq "“a”—"} "smart quotes and dashes"
    lw::freeDoc quotes
    lw::setPreferences smartQuotes {b 0} smartDashes {b 0}
    # Native file round trip through disk
    set native [file join $dir test.leanwrite]
    lw::savePath $w $native
    check {![lw::state $w dirty] && [file exists $native]} "save as .leanwrite"
    set before [text $w]
    lw::newDoc doc2
    lw::openPath doc2 $native
    check {[text doc2] eq $before && [lw::state doc2 runs] eq [lw::state $w runs]} "native file reopens identically"
    check {[lindex [lw::pref recentFiles] 0] eq [lw::realPath $native]} "Open Recent remembers the file"
    foreach number {1e999999999 -1.2E-0001001 0e+01001} {
        refused {lw::jsonLine "\{\"n\":\[$number\]\}"} "refuse $number before calling Lean" "Invalid LeanWrite document."
    }
    set numbers {[1e1000,2E-001000,"1e999999999"]}
    check {[lw::jsonLine $numbers] eq $numbers} "exponents up to 1000 and text that looks like a number are kept"
    set bad [file join $dir bad.leanwrite]
    lw::writeAtomic $bad {{"n":1e1001}}
    refused {lw::openPath doc2 $bad} "a bad exponent is refused on open" "Invalid LeanWrite document."
    check {[text doc2] eq $before && $::lw::D(doc2,file) eq [lw::realPath $native]} "the open document stays"
    lw::writeAtomic $bad {[{"Name":1e-1001}]}
    refused {lw::mailMerge doc2 $bad $dir} "mail merge refuses a bad exponent" "Invalid LeanWrite document."
    lw::call doc2 [lw::op replace first {n 0} last {n 0} text {s X}]
    lw::savePath doc2 $native
    check {[file exists $native.bak]} "saving over a file keeps a .bak of the previous one"
    set f [open $native a]; puts $f ""; close $f
    set changed [lw::readBounded $native $::lw::nativeLimit file]
    set ::lw::answers {cancel}
    check {![lw::savePath doc2 $native] && [lw::readBounded $native $::lw::nativeLimit file] eq $changed} "a file changed by another program is not overwritten without asking; Cancel is not an error"
    set elsewhere [file join $dir elsewhere.leanwrite]
    set ::lw::answers [list saveas $elsewhere]
    check {[lw::savePath doc2 $native] && [file exists $elsewhere] && [lw::readBounded $native $::lw::nativeLimit file] eq $changed && $::lw::D(doc2,file) eq [lw::realPath $elsewhere]} "Save As from that question writes a new file and leaves the changed one alone"
    lw::freeDoc doc2
    lw::newDoc doc2
    lw::openPath doc2 $native
    lw::call doc2 [lw::op replace first {n 0} last {n 0} text {s Y}]
    set f [open $native a]; puts $f ""; close $f
    set changed [lw::readBounded $native $::lw::nativeLimit file]
    set ::lw::answers {overwrite}
    check {[lw::savePath doc2 $native] && ![lw::state doc2 dirty] && [lw::readBounded $native.bak $::lw::nativeLimit file] eq $changed} "Overwrite saves and keeps the other program's version as .bak"
    if {!$::lw::windows} {
        file link -symbolic [file join $dir link.leanwrite] $native
        lw::newDoc linked
        lw::openPath linked [file join $dir link.leanwrite]
        lw::savePath linked [file join $dir link.leanwrite]
        check {[file type [file join $dir link.leanwrite]] eq "link"} "saving through a symbolic link keeps the link"
        lw::freeDoc linked
    }
    # RTF, ODT and plain text
    set rtf [file join $dir test.rtf]
    lw::savePath $w $rtf
    lw::newDoc doc3
    lw::openPath doc3 $rtf
    check {[text doc3] eq $before} "RTF written by Lean reopens with the same text"
    check {[dict get [styleOf doc3 0] bold]} "RTF keeps formatting"
    set f [open [file join $dir foreign.rtf] wb]; puts -nonewline $f "{\\rtf1\\ansi{\\*\\generator Other;}\\pard\\plain\\listoverride1 Hi}"; close $f
    refused {lw::openPath doc3 [file join $dir foreign.rtf]} "RTF with unknown control words is refused, the document stays"
    check {[text doc3] eq $before} "and the open document is unchanged"
    set odt [file join $dir test.odt]
    lw::savePath doc3 $odt
    lw::newDoc odt
    lw::openPath odt $odt
    check {[text odt] eq $before && [lw::state odt runs] eq [lw::state doc3 runs]} "ODT written by Lean reopens identically"
    set f [open $odt rb]; set package [read $f]; close $f
    refused {lw::unzip [string replace $package 60 60 X]} "a damaged ODT package is refused"
    set deflated [lw::zipStore {a.txt one b.txt two}]
    check {[lw::unzip $deflated] eq {a.txt one b.txt two}} "ZIP package round trip"
    refused {lw::xmlJson {<!DOCTYPE x><x/>}} "XML with a DTD is refused"
    refused {lw::xmlJson {<a><b></a></b>}} "XML that is not well formed is refused"
    check {[lw::xmlJson {<?xml version="1.0"?><t:p xmlns:t="urn:oasis:names:tc:opendocument:xmlns:text:1.0" t:a="1&lt;2">x&#233;<t:s/></t:p>}] eq {{"tag":"text:p","attrs":{"text:a":"1<2"},"children":["xé",{"tag":"text:s","attrs":{},"children":[]}]}}} "XML names get their usual prefixes"
    lw::call odt [lw::op setList kind {s bullet}]
    refused {lw::savePath odt $odt} "ODT refuses what its format here cannot keep"
    lw::freeDoc odt
    set txt [file join $dir test.txt]
    set ::lw::answers {0 1}
    refused {lw::savePath doc3 $txt} "plain text asks before dropping formatting" "*Conversion cancelled*"
    lw::savePath doc3 $txt
    lw::newDoc doc4
    lw::openPath doc4 $txt
    check {[text doc4] eq $before && ![lw::isRich doc4]} "plain text saves and opens through Lean's interchange validation"
    refused {lw::openPath doc4 [file join $dir x.doc]} "other formats are refused with the list of what opens" "*opens .leanwrite, .rtf, .odt, .txt and .docx*"
    set word [file join $dir copy.docx]
    lw::newDoc wordSource
    put wordSource "  Hi & <café> 😀\tthere\n\nlast\n"
    pick wordSource 2 4
    lw::call wordSource [lw::op setStyle bold {b 1} color {s "#224466"}]
    set ::lw::answers {0 1}
    check {![lw::savePath wordSource $word] && ![file exists $word]} "cancelling a Word export writes nothing"
    check {![lw::savePath wordSource $word] && [file exists $word] && [lw::state wordSource dirty]} "Word copy writes without clearing unsaved state"
    lw::newDoc wordReader
    lw::openPath wordReader $word
    check {[text wordReader] eq [text wordSource] && [dict get [styleOf wordReader 2] bold] && [dict get [styleOf wordReader 2] color] eq "#224466"} "Word keeps text, whitespace and basic formatting"
    set broken [file join $dir unsupported.docx]
    set xml {<z:document xmlns:z="http://schemas.openxmlformats.org/wordprocessingml/2006/main"><z:body><z:tbl/></z:body></z:document>}
    lw::writeAtomic $broken [lw::zipStore [list {[Content_Types].xml} {} word/document.xml $xml]] 0
    refused {lw::openPath wordReader $broken} "Word import refuses tables it cannot represent" "*cannot import*"
    check {[text wordReader] eq [text wordSource]} "refused Word import preserves the open document"
    lw::freeDoc wordReader
    lw::freeDoc wordSource
    # A converted copy must not take the place of a dirty rich document.
    lw::newDoc richExport
    lw::openPath richExport $native
    lw::call richExport [lw::op replace first {n 0} last {n 0} text {s Draft}]
    set stamp $::lw::D(richExport,stamp)
    lw::writeRecovery richExport
    check {$::lw::D(richExport,recovery) eq ""} "automatic recovery starts off"
    lw::setRecoveryEnabled 1
    lw::writeRecovery richExport
    set recovery $::lw::D(richExport,recovery)
    set copy [file join $dir rich-copy.txt]
    set ::lw::answers [list $copy 1]
    check {![lw::saveAs richExport]} "exporting a converted copy does not count as saving the document"
    check {[lw::state richExport dirty] && $::lw::D(richExport,file) eq [lw::realPath $native] &&
        $::lw::D(richExport,format) eq "native" && $::lw::D(richExport,stamp) eq $stamp} "converted copy leaves the original file and dirty state"
    check {$recovery ne "" && [file exists $recovery]} "converted copy keeps the recovery file"
    lw::newDoc exportedText
    lw::openPath exportedText $copy
    check {[text exportedText] eq [text richExport] && ![lw::isRich exportedText]} "converted copy holds the current characters"
    lw::freeDoc exportedText
    lw::dropRecovery richExport
    lw::freeDoc richExport
    # Structure: table, footnote, comment thread, tracked change, named style, image
    pick doc4 0 0
    lw::call doc4 [lw::op insertTable rows {n 2} columns {n 2}]
    check {[kinds doc4] eq "table" && [string match "Cell 1,1\n*" [text doc4]]} "insert table"
    pick doc4 0 0
    lw::call doc4 [lw::op table action {s rowBelow}]
    lw::call doc4 [lw::op table action {s set} header {n 1}]
    lw::call doc4 [lw::op table action {s set} background {n 3}]
    set table [lindex [lw::state doc4 annotations] 0]
    check {[dict get $table last] - [dict get $table first] > 36 && [lindex [lw::tableSettings $table] 0] == 1 && 3 in [split [lindex [lw::tableSettings $table] 3] ,]} "table rows, header and cell background"
    pick doc4 0 4
    lw::call doc4 [lw::op annotate kind {s comment} text {s Why?}]
    set id [dict get [lindex [lw::commentThreads doc4] 0] id]
    lw::call doc4 [lw::op replyComment id [list n $id] text {s Because}]
    lw::call doc4 [lw::op resolveComment id [list n $id] resolved {b 1}]
    check {[llength [lw::commentThreads doc4]] == 1 && [string match "*resolved*Why?*Because*" [lw::commentText doc4 $id]]} "comment thread with a reply, resolved"
    lw::call doc4 [lw::op insertFootnote text {s {A note}}]
    lw::setPreferences author {s Ada}
    lw::command doc4 [lw::op tracking enabled {b 1}]
    lw::command doc4 [lw::op replace first {n 0} last {n 0} text {s Tracked}]
    set r [lindex [lw::state doc4 revisions] 0]
    check {[dict get $r author] eq "Ada" && [regexp {^\d{4}-\d\d-\d\d \d\d:\d\d$} [dict get $r date]]} "a tracked change records the name and the time"
    lw::call doc4 [lw::op review id [list n [dict get $r id]] accept {b 1}]
    check {[llength [lw::state doc4 revisions]] == 0} "accept a tracked change"
    set n [expr {[lw::state doc4 characters] - 4}]
    pick doc4 $n [expr {$n + 3}]
    lw::command doc4 [lw::op format kind {s italic}]
    set r [lindex [lw::state doc4 revisions] 0]
    check {[dict get $r formatting] && [dict get [styleOf doc4 $n] italic]} "formatting is tracked"
    lw::call doc4 [lw::op review id [list n [dict get $r id]] accept {b 0}]
    check {![dict get [styleOf doc4 $n] italic]} "rejecting it restores the old formatting"
    lw::call doc4 [lw::op tracking enabled {b 0}]
    pick doc4 0 0
    refused {lw::photo [lw::base64 $::lw::test::gif] 100} "GIF is refused before decoding" "Invalid or oversized image*"
    refused {lw::photo {<svg width="1" height="1"></svg>} 100} "SVG is refused before decoding" "Invalid or oversized image*"
    lw::call doc4 [lw::op insertImage data [list s $png] caption {s Dot} width {n 24}]
    check {"image" in [kinds doc4]} "insert image"
    set native2 [file join $dir structure.leanwrite]
    lw::savePath doc4 $native2
    lw::newDoc doc5
    lw::openPath doc5 $native2
    check {[lw::state doc5 annotations] eq [lw::state doc4 annotations] && [text doc5] eq [text doc4]} "structure survives the native format"
    refused {lw::savePath doc4 $rtf} "RTF refuses documents with structure"
    # Copy and paste with structure
    pick doc4 0 [lw::state doc4 characters]
    lw::copySelection doc4
    lw::newDoc target
    lw::command target [lw::pasteRequest 0 0 0]
    check {[text target] eq [text doc4] && [lsort [kinds target]] eq [lsort [kinds doc4]]} "paste between windows keeps the structure"
    lw::newDoc target2
    lw::command target2 [lw::pasteRequest 0 0 1]
    check {[kinds target2] eq "" && ![lw::isRich target2]} "paste and match style"
    # Lists: the numbers are not text
    put target2 "one\ntwo\nthree"
    pick target2 0 13
    lw::command target2 [lw::op setList kind {s number}]
    check {[lw::state target2 markers] eq {{0 1.} {4 2.} {8 3.}} && [text target2] eq "one\ntwo\nthree"} "numbered list markers"
    # Recovery snapshot, Private mode and mail merge
    lw::writeRecovery target2
    set ::lw::docs {target2}
    lw::setRecoveryEnabled 0
    check {![file exists $::lw::D(target2,recovery)]} "turning recovery off removes the current copy"
    lw::setRecoveryEnabled 1
    lw::writeRecovery target2
    set copies [glob -nocomplain -directory [lw::recoveryDir] *.leanwrite]
    check {[llength $copies] == 1} "recovery copy written for unsaved changes"
    check {[lw_running [pid]] && ![lw_running 999999999] && [lw::orphanedCopies] eq ""} "another running LeanWrite's copies are left alone"
    file copy [lindex $copies 0] [file join [lw::recoveryDir] 1-999999999-1.leanwrite]
    check {[file tail [lw::orphanedCopies]] eq "1-999999999-1.leanwrite"} "copies of a LeanWrite that has stopped are offered"
    file delete [lw::orphanedCopies]
    lw::newDoc doc6
    lw::call doc6 [lw::op recoverNative file [list r [lw::jsonLine [lw::readBounded [lindex $copies 0] 10000000 x]]]]
    check {[text doc6] eq [text target2] && [lw::state doc6 dirty]} "recovered copy opens unsaved"
    set ::lw::docs {target2 doc6}
    lw::setPreferences privateMode {b 1}
    check {[glob -nocomplain -directory [lw::recoveryDir] *.leanwrite] eq "" && [lw::pref recentFiles] eq ""} "Private mode removes recovery copies and the recent list"
    refused {lw::engineCall $::lw::D(target2,chan) [lw::op exportRecovery]} "the engine refuses recovery copies in Private mode" "*Private mode*"
    refused {lw::engineCall $::lw::D(target2,chan) [lw::op exportStructured system {b 1}]} "and text for the system clipboard" "*Private mode*"
    pick target2 0 3
    lw::copySelection target2
    check {[dict get $::lw::clip text] eq "one"} "copying inside LeanWrite still works"
    lw::setPreferences privateMode {b 0} defaultSize {n 30} recentFiles {r []}
    set ::lw::docs {}
    set saved $::lw::prefs
    lw::loadSettings
    check {$::lw::prefs eq $saved && [lw::pref defaultSize] == 30} "preferences are saved and read back"
    lw::newDoc sized
    check {[dict get [lw::state sized typing] size] == 30 && ![lw::state sized dirty]} "new documents start with the chosen font size"
    lw::setPreferences defaultSize {n 24}
    lw::call doc6 [lw::op new]
    lw::call doc6 [lw::op replace first {n 0} last {n 0} text {s "Dear {{Name}},"}]
    lw::call doc6 [lw::op mailMerge records {r {[{"Name":"Ada"},{"Name":"Alan"}]}}]
    set files [lw_json_items [lw_json_raw $::lw::D(doc6,line) files]]
    check {[llength $files] == 2 && [string first Ada [lindex $files 0]] >= 0} "mail merge returns one native file per record"
    # The examples shipped with LeanWrite
    foreach example [lsort [glob -nocomplain -directory [file join $::lw_resources examples] *.rtf *.leanwrite]] {
        lw::newDoc example
        lw::openPath example $example
        check {[lw::state example characters] > 0} "opens [file tail $example]"
        if {[file tail $example] eq "Welcome.rtf"} {
            check {[string match "*Command-Z*Ctrl+Z*Shift-Command-Z*Ctrl+Shift+Z*" [text example]]} "Welcome gives the shortcuts for all systems"
        }
        lw::freeDoc example
    }
    # Help
    check {[file exists [file join $::lw_resources README.txt]]} "Help, LeanWrite Read Me has its file"
    check {[file exists [file join $::lw_resources "LeanWrite User Guide.pdf"]]} "Help, LeanWrite User Guide has its file"
    # Helpers
    check {[regexp {^\d+\.\d+(\.\d+)?(-[0-9A-Za-z.]+)? \{Lean 4\.[^ ]+\} [1-9]\d*$} [lw::versions]]} "the About box knows the release version, the Lean version and the build number"
    check {[lw::cleanText "a\r\nb\rc\u0000\u0007\td"] eq "a\nb\nc\td"} "text from other programs is cleaned"
    check {[lw::words "One two\nthree\f"] == 3 && [lw::paragraphs "One\n\ntwo\fthree"] == 3} "word and paragraph counts"
    check {[lw_json_parse {{"a":[1,"xé😀",true,null],"b":{}}}] eq [list a [list 1 "xé😀" 1 {}] b {}]} "JSON parser"
    check {[lw_json_quote "a\"b\\\n\u0001é"] eq "\"a\\\"b\\\\\\n\\u0001é\""} "JSON string quoting"
    foreach d {doc1 doc2 doc3 doc4 doc5 doc6 target target2 sized} { lw::freeDoc $d }
}

proc lw::test::key {w event} {
    variable direct
    # Key events go to the window with the focus, which the display grants a little later.
    for {set i 0} {$i < 100 && !$direct && [focus] ne "$w.text"} {incr i} { focus -force $w.text; update; after 20 }
    if {!$direct && $::lw::windows && [focus] ne "$w.text"} {
        # A Windows session without a desktop (a service, ssh) never shows the window or grants the focus.
        puts "NOTE: no keyboard focus in this session; the key bindings are called directly"
        set direct 1
    }
    if {$direct} { pressDirectly $w.text $event } else { event generate $w.text $event }
    update
}
# What Tk does with a key event: in each binding tag the script bound to the key, or to a
# virtual event that the key stands for, until one of them breaks.
proc lw::test::pressDirectly {t event} {
    bind LwTestKey $event {#}
    set event [lindex [bind LwTestKey] 0]
    bind LwTestKey $event {}
    set found 0
    foreach tag [bindtags $t] {
        set script [bind $tag $event]
        if {$script eq ""} {
            foreach virtual [event info] {
                if {$event in [event info $virtual]} { set script [bind $tag $virtual] }
                if {$script ne ""} break
            }
        }
        if {$script eq ""} continue
        set found 1
        if {[catch {uplevel #0 [string map [list %W $t %% %] $script]} message options] == 1} { return -options $options $message }
        if {[dict get $options -code] == 3} break
    }
    if {!$found} { error "nothing is bound to $event" }
}
proc lw::test::cursor {w n} {
    set real ::lw::tk$w.text
    $real tag remove sel 1.0 end
    $real mark set insert [lw::idx $w $n]
    lw::syncSelection $w
}
proc lw::test::select {w a b} {
    set real ::lw::tk$w.text
    $real tag remove sel 1.0 end
    $real tag add sel [lw::idx $w $a] [lw::idx $w $b]
    $real mark set insert [lw::idx $w $b]
    lw::syncSelection $w
}
# The style tag of one character, and one of its settings.
proc lw::test::shown {w n option} {
    set real ::lw::tk$w.text
    return [$real tag cget [lsearch -inline [$real tag names [lw::idx $w $n]] style*] $option]
}
proc lw::test::pixel {image x y} { return [$image get $x $y] }

# Leave testing off so closing the last window really exits. Record the alerts.
proc lw::test::startupFiles {dir} {
    lw::guiInit
    variable alerts {}
    proc ::tk_messageBox {args} { lappend ::lw::test::alerts [dict get $args -detail] }
    set missing [file join $dir missing.txt]
    set bad [file join $dir broken.leanwrite]
    lw::writeAtomic $bad "?"
    lw::openFilesAtStart [list $missing $bad]
    set w [lindex $::lw::docs 0]
    check {[llength $alerts] == 2 && [string match "*missing.txt*" [lindex $alerts 0]] &&
           [string match "*broken.leanwrite*" [lindex $alerts 1]]} "each failed file is named"
    check {[llength $::lw::docs] == 1 && $::lw::D($w,file) eq "" && [text $w] eq "" && ![lw::state $w dirty]} "all files failed, leaving an empty window"
    set alerts {}
    lw::openFilesAtStart [list $missing [file join $::lw_resources examples Welcome.rtf] $bad]
    check {[llength $alerts] == 2 && [llength $::lw::docs] == 1 &&
           [string match "Welcome to LeanWrite*" [text $w]]} "startup opens the remaining file"
}

proc lw::test::gui {dir} {
    variable png
    variable jpeg
    if {$::argv eq {--gui-self-test -- startup}} { startupFiles $dir; return }
    set ::lw::testing 1
    lw::guiInit
    if {!$::lw::windows} {
        check {[info commands ::send] eq "" && [tk appname] ni [winfo interps]} "Tk no longer accepts send"
    }
    set output [runCommand $dir 0 --gui-self-test -- startup]
    check {[string match "*PASS: startup opens the remaining file*" $output]} "a failed first file does not end the program"
    check {[info commands ::ttk::frame] ne "" && [info commands ::lw::ttk::frame] eq ""} "Tk's own dialogs find the ttk widgets"
    set w [lw::newWindow]
    set t $w.text
    set real ::lw::tk$t
    update
    check {![catch {ttk::combobox::PopdownWindow $w.tools.font}]} "the toolbar's lists can drop down"
    focus -force $t
    tk::TextInsert $t "Hello world"
    check {[text $w] eq "Hello world" && [$real get 1.0 end-1c] eq "Hello world"} "typing goes through Lean and is drawn"
    key $w <Key-Return>
    tk::TextInsert $t "Second"
    check {[text $w] eq "Hello world\nSecond"} "Return inserts a paragraph break"
    select $w 0 5
    lw::fmt $w bold
    check {[font actual [shown $w 0 -font] -weight] eq "bold" && [lw::state $w dirty]} "bold is drawn with a bold font"
    key $w <Control-X>
    check {[font actual [shown $w 0 -font] -overstrike]} "Ctrl+Shift+X strikes through"
    lw::highlight $w 1
    lw::position $w 1
    check {[shown $w 0 -background] eq "#ffff00" && [string match {[1-9]*} [shown $w 0 -offset]]} "highlight and superscript are drawn"
    lw::clearFormatting $w
    check {[shown $w 0 -background] eq "" && [font actual [shown $w 0 -font] -weight] eq "normal"} "clear formatting"
    cursor $w 18
    key $w <BackSpace>
    check {[text $w] eq "Hello world\nSecon"} "BackSpace deletes through Lean"
    lw::undo $w
    check {[text $w] eq "Hello world\nSecond"} "undo"
    select $w 6 11
    tk::TextInsert $t "Lean"
    check {[text $w] eq "Hello Lean\nSecond"} "typing over a selection is one replacement"
    lw::undo $w
    check {[text $w] eq "Hello world\nSecond"} "and one undo step"
    cursor $w 12
    lw::align $w center
    check {[shown $w 12 -justify] eq "center"} "paragraph alignment is drawn"
    select $w 12 18
    set ::lw::D($w,ui,size) 18.5
    lw::changeSize $w
    check {[dict get [styleOf $w 12] size] == 37} "font size from the toolbar"
    set ::lw::D($w,ui,style) "Heading 2"
    lw::chosenStyle $w
    check {[kinds $w] eq "heading" && [font actual [shown $w 12 -font] -size] == 16 && $::lw::D($w,ui,style) eq "Heading 2"} "paragraph style from the toolbar"
    lw::copyStyle $w
    select $w 0 5
    lw::pasteStyle $w
    check {[dict get [styleOf $w 0] size] == 32 && [text $w] eq "Hello world\nSecond"} "copy and paste style"
    cursor $w 18
    key $w <Shift-Up>
    key $w <Shift-Home>
    lw::fmt $w italic
    key $w <Shift-Right>
    check {[lw::state $w first] == 1 && [lw::state $w last] == 18} "extending a selection with the keyboard, also after formatting it"
    # Clipboard
    clipboard clear
    clipboard append "pasted\r\n"
    cursor $w 0
    lw::paste $w
    check {[string match "pasted\nHello*" [text $w]]} "paste text from another program"
    lw::selectAll $w
    lw::copy $w
    check {[clipboard get] eq [text $w]} "copy puts the text on the system clipboard"
    if {!$::lw::windows} {
        check {[string range [clipboard get -type text/rtf] 1 5] eq "\\rtf1"} "and RTF for other programs"
        check {[selection get -selection PRIMARY] eq [text $w]} "the middle-button selection holds the document's text"
    }
    set w2 [lw::newWindow]
    lw::paste $w2
    check {[text $w2] eq [text $w] && [kinds $w2] eq [kinds $w] && [lw::state $w2 runs] eq [lw::state $w runs]} "paste in another window keeps formatting and structure"
    clipboard clear
    clipboard append "outside"
    lw::setPreferences privateMode {b 1}
    lw::selectAll $w
    lw::copy $w
    check {[clipboard get] eq "outside"} "Private mode leaves the system clipboard alone"
    lw::selectAll $w2
    lw::paste $w2
    check {[text $w2] eq [text $w]} "and paste uses LeanWrite's own buffer"
    lw::setPreferences privateMode {b 0}
    lw::destroyDoc $w2
    # Find
    lw::showFind $w
    update
    set body $w.find.body
    set from $body.query
    foreach name {replacement options.case options.whole options.wild buttons.previous buttons.next buttons.one buttons.all query} {
        set to $body.$name
        check {[tk_focusNext $from] eq $to && [tk_focusPrev $to] eq $from} "Tab and Shift+Tab between $from and $to"
        set from $to
    }
    if {$::lw::test::direct} {
        ttk::entry::Insert $body.query fish
        ttk::entry::Insert [tk_focusNext $body.query] cat
    } else {
        focus -force $body.query
        update
        foreach key {f i s h Tab c a t} { event generate [focus] <Key-$key>; update }
    }
    check {$::lw::D($w,find,query) eq "fish" && $::lw::D($w,find,replacement) eq "cat"} "typing after Tab goes to Replace"
    set ::lw::D($w,find,query) Second
    lw::find $w 0
    check {[$real get sel.first sel.last] eq "Second"} "find selects and shows the match"
    lw::selectAll $w
    select $w 0 6
    lw::useSelectionForFind $w
    check {$::lw::D($w,find,query) eq "pasted"} "use selection for find"
    destroy $w.find
    # Files
    set native [file join $dir gui.leanwrite]
    lw::savePath $w $native
    check {![lw::state $w dirty] && [string match "gui.leanwrite*" [wm title $w]]} "save updates the title"
    set copy [lw::duplicate $w]
    check {[text $copy] eq [text $w] && [lw::state $copy dirty] && [string match "*gui copy*" [wm title $copy]]} "duplicate"
    lw::destroyDoc $copy
    cursor $w 0
    tk::TextInsert $t "unsaved "
    set ::lw::answers {1}
    lw::revert $w
    check {[string match "pasted*" [text $w]] && ![lw::state $w dirty]} "revert to saved"
    lw::recentMenu $w.menu.file.recent
    check {[$w.menu.file.recent entrycget 0 -label] eq "gui.leanwrite"} "Open Recent lists the file"
    set w2 [lw::newWindow]
    lw::destroyDoc $w2
    set w3 [lw::openFile $native]
    check {$w3 eq $w} "opening an open file shows its window"
    lw::destroyDoc $w
    set w [lw::openFile $native]
    set t $w.text
    set real ::lw::tk$t
    check {[string match "pasted*" [$real get 1.0 end-1c]]} "reopened document is drawn"
    # Lists: the numbers are drawn, not part of the text
    put $w "one\ntwo"
    lw::selectAll $w
    lw::clearFormatting $w
    lw::makeList $w number
    check {[string match "1.*one\n2.*two" [$real get 1.0 end-1c]] && [text $w] eq "one\ntwo"} "list numbers are drawn"
    cursor $w 4
    check {[$real compare insert == [lw::idx $w 4]] && [lw::count $w insert] == 4} "the cursor stands after the number"
    key $w <Left>
    check {[lw::state $w first] == 3} "Left steps over the number"
    key $w <Right>
    check {[lw::state $w first] == 4} "Right steps over the number"
    key $w <Control-Left>
    check {[lw::state $w first] == 0} "Ctrl+Left steps over the number"
    cursor $w 7
    key $w <Return>
    check {[text $w] eq "one\ntwo\n" && [string match "*3.*" [$real get 3.0 end]]} "Return adds an item"
    key $w <Tab>
    check {[dict get [lw::state $w typing] list] == 4 && [text $w] eq "one\ntwo\n"} "Tab makes it a level deeper"
    key $w <Shift-Tab>
    check {[dict get [lw::state $w typing] list] == 2} "Shift+Tab moves it back"
    key $w <Return>
    check {[dict get [lw::state $w typing] list] == 0 && [text $w] eq "one\ntwo\n"} "Return on an empty item ends the list"
    cursor $w 4
    key $w <BackSpace>
    check {[llength [lw::state $w markers]] == 1 && [text $w] eq "one\ntwo\n"} "BackSpace at the start of an item makes it ordinary text"
    $real mark set insert "1.0"
    lw::syncSelection $w
    check {[$real compare insert == [lw::idx $w 0]]} "the cursor does not stay inside a number"
    # Tables
    put $w ""
    lw::makeList $w none
    set ::lw::answers {{2 2}}
    lw::table $w
    check {[$real get sel.first sel.last] eq "Cell 1,1" && [string match "1,1 Cell 1,1\n1,2 Cell 1,2\n2,1*" [$real get 1.0 end]]} "insert table, first cell selected, cells labelled"
    tk::TextInsert $t "Name"
    check {[string match "Name\nCell 1,2\n*" [text $w]]} "typing fills the first cell"
    lw::tableMenuState $w $w.menu.table
    check {[$w.menu.table entrycget "Delete Row" -state] eq "normal"} "table commands are on inside a table"
    lw::tableAction $w columnRight
    set ::lw::answers {1 2,1,1}
    lw::tableSetting $w header
    lw::tableSetting $w widths
    lw::tableAction $w set background {n 4}
    set table [lindex [lw::state $w annotations] 0]
    check {[dict get $table level] == 3 && [lrange [lw::tableSettings $table] 0 2] eq {1 1 2,1,1}} "add a column, set header rows and widths"
    # Insert Column Right puts the cursor in the new cell, so the background is that cell's.
    check {"cell1,head" in [$real tag names 1.0] && "cell1,4" in [$real tag names 2.0]} "the new cell has the cursor; its background and the header shading are drawn"
    lw::tableAction $w deleteTable
    lw::tableMenuState $w $w.menu.table
    check {[kinds $w] eq "" && [$w.menu.table entrycget "Delete Row" -state] eq "disabled"} "delete the table"
    # Pictures
    put $w "ab"
    cursor $w 1
    lw::formatMenuState $w $w.menu.format
    check {[$w.menu.format entrycget "Rotate Image Right" -state] eq "disabled" && [$w.menu.format entrycget "Image: Size, Crop, Rotate, Wrap…" -state] eq "disabled"} "image commands are off when no image is selected"
    set ::lw::answers {{Dot 24}}
    set file [file join $dir red-blue.jpg]
    set f [open $file wb]; puts -nonewline $f [binary decode base64 $jpeg]; close $f
    set ::lw::answers {{"Two colours" 40}}
    uplevel #0 [$w.menu.format cget -postcommand]
    check {[$w.menu.format entrycget "Rotate Image Right" -state] eq "disabled"} "image commands are off without an image"
    lw::insertImage $w $file
    set shown [$real image cget [lw::idx $w 1] -image]
    set width [image width $shown]
    check {abs($width - [winfo fpixels $t 40p]) <= 1 && abs([image height $shown] * 2 - $width) <= 1} "a JPEG is drawn at its width in points"
    lassign [pixel $shown 2 4] r g b
    lassign [pixel $shown [expr {$width - 3}] 4] r2 g2 b2
    check {$r > 200 && $b < 60 && $r2 < 60 && $b2 > 200} "with the right colours"
    cursor $w 2
    lw::formatMenuState $w $w.menu.format
    check {[$w.menu.format entrycget "Rotate Image Left" -state] eq "normal"} "image commands are on with the cursor after an image"
    lw::rotateImage $w 90
    set shown [$real image cget [lw::idx $w 1] -image]
    lassign [pixel $shown 5 2] r g b
    check {[image height $shown] > [image width $shown] && $r > 200 && $b < 60} "rotated clockwise: the left side is on top"
    set ::lw::answers {{Blue 40 0 50 0 0 0 none}}
    lw::imageSettings $w
    set shown [$real image cget [lw::idx $w 1] -image]
    lassign [pixel $shown 3 3] r g b
    check {$b > 200 && $r < 60 && abs([image height $shown] - [image width $shown]) <= 1} "cropped to its right half"
    cursor $w 0
    lw::call $w [lw::op insertImage data [list s $png] caption {s Dot} width {n 24}]
    check {[llength [$real image names]] == 2} "PNG and JPEG are drawn in the line"
    check {[lw::count $w end-1c] == [lw::state $w characters]} "widget positions match Lean's character positions"
    set f [open [file join $dir bad.jpg] wb]; puts -nonewline $f "\xff\xd8\xffnonsense"; close $f
    refused {lw::insertImage $w [file join $dir bad.jpg]} "a damaged image is refused"
    set path [file join $dir picture.leanwrite]
    set pic [lw::newWindow]
    lw::call $pic [lw::op insertImage data [list s $::lw::test::gif] caption {s Dot} width {n 24}]
    lw::savePath $pic $path
    lw::destroyDoc $pic
    set pic [lw::openFile $path]
    lw::setZoom $pic 2
    check {[kinds $pic] eq "image" && [::lw::tk$pic.text get 1.0 end-1c] eq [text $pic]} "an unsupported picture keeps its placeholder after open and zoom"
    cursor $pic 1
    tk::TextInsert $pic.text "after"
    check {[string match "*after" [text $pic]] && [kinds $pic] eq "image"} "the document is still editable"
    lw::destroyDoc $pic
    # Links, bookmarks, comments, spelling
    put $w "go there recieve"
    lw::selectAll $w
    lw::clearFormatting $w
    select $w 3 8
    set ::lw::answers {place #place}
    lw::annotate $w bookmark x
    select $w 0 2
    lw::annotate $w link x
    cursor $w 12
    lw::followLink $w [lw::idx $w 0]
    check {[lw::state $w first] == 3 && [lw::state $w last] == 8} "a #bookmark link goes to its bookmark"
    cursor $w 16
    set ::lw::answers {place}
    lw::reference $w
    check {[lw::state $w first] == [lw::state $w last] && [string match "*there" [string range [text $w] 0 [lw::state $w first]-1]]} "after Insert Cross-reference the cursor is after the new text, nothing selected"
    lw::undo $w
    set link [lindex [lw::state $w annotations] [lsearch [kinds $w] link]]
    foreach target {file:///etc/passwd calc.exe} {
        dict set ::lw::D($w,state) annotations [list [dict replace $link text $target]]
        refused {lw::followLink $w [lw::idx $w 0]} "a link to $target is not opened" "*only http, https and mailto*"
    }
    lw::call $w [lw::op state]
    check {"misspelled" in [$real tag names [lw::idx $w 10]]} "a misspelled word is underlined"
    set menu [lw::buildContextMenu $w 10]
    check {![catch {$menu index receive}]} "the context menu suggests a spelling"
    $menu invoke receive
    check {[text $w] eq "go there receive"} "and choosing it replaces the word"
    select $w 3 8
    set ::lw::answers {{{A remark}}}
    lw::annotate $w comment x
    lw::showComments $w
    update
    set ::lw::D($w,commentReply) "An answer"
    $w.comments.body.buttons.reply invoke
    check {[string match "*A remark*An answer*" [$w.comments.body.text get 1.0 end]]} "comments window: reply"
    $w.comments.body.buttons.resolve invoke
    check {"resolved" in [$real tag names [lw::idx $w 4]]} "comments window: resolve"
    $w.comments.body.buttons.delete invoke
    check {![winfo exists $w.comments] && "comment" ni [kinds $w]} "comments window: delete"
    # Tracked changes
    $w.menu.review invoke "Track Changes"
    select $w 9 16
    key $w <Control-b>
    check {[lw::state $w tracking] && [dict get [lindex [lw::state $w revisions] 0] formatting]} "formatting with Track Changes on is recorded"
    set ::lw::answers {1}
    lw::reviewChanges $w
    check {[lw::state $w revisions] eq "" && ![dict get [styleOf $w 9] bold]} "and can be rejected"
    $w.menu.review invoke "Track Changes"
    # Fields that need page layout are left alone
    lw::call $w [lw::op select first {n 0} last {n 0}]
    lw::call $w [lw::op insertPageField count {b 0} pageStarts {r [0]}]
    refused {lw::updateFields $w} "page number fields are not overwritten without a page layout" "*Only the macOS app lays out pages*"
    # Ruler, zoom, parts of the window, counts
    put $w "one two three"
    cursor $w 2
    lw::togglePart $w ruler
    update
    lassign [lw::rulerMetrics $w] x0 k width
    lw::rulerPress $w [expr {$x0 + 100 * $k}] 18
    check {[lw::tabStops $w] eq "100"} "a click on the ruler adds a tab stop"
    lw::rulerPress $w [expr {$x0 + 100 * $k}] 18
    lw::rulerDrag $w [expr {$x0 + 150 * $k}]
    lw::rulerRelease $w 18
    check {[lw::tabStops $w] eq "150" && abs([winfo fpixels $t [lindex [$real cget -tabs] 0]] - 150 * $k) < 2} "dragging moves it"
    lw::rulerPress $w [expr {$x0 + 150 * $k}] 18
    lw::rulerRelease $w 200
    check {[lw::tabStops $w] eq ""} "dragging it off the ruler removes it"
    lw::rulerPress $w $x0 18
    lw::rulerDrag $w [expr {$x0 + 36 * $k}]
    lw::rulerRelease $w 18
    check {[dict get [styleOf $w 0] indent] == 720} "the left marker sets the indent"
    key $w <Control-M>
    check {[dict get [styleOf $w 0] indent] == 0} "Ctrl+Shift+M takes half an inch away"
    set before [font actual [shown $w 0 -font] -size]
    lw::setZoom $w 2
    check {[font actual [shown $w 0 -font] -size] == 2 * $before && [string match "*200%*" [$w.status cget -text]]} "zoom"
    lw::setZoom $w 1
    select $w 0 7
    check {[string match "2 of 3 words selected*" [$w.status cget -text]]} "the status line counts words, also of the selection"
    lw::togglePart $w tools
    check {"$w.tools" ni [pack slaves $w]} "hide the toolbar"
    lw::togglePart $w tools
    # Preferences window
    lw::showPreferences
    update
    .prefs.b.private invoke
    check {[lw::privateMode] && [string match "*Private mode*" [$w.status cget -text]]} "Private mode from the Preferences window"
    check {[.prefs.b.recovery instate disabled]} "Private mode disables the recovery opt-in control"
    .prefs.b.private invoke
    .prefs.b.recovery invoke
    check {[lw::recoveryAllowed]} "recovery can be enabled in the Preferences window"
    .prefs.b.recovery invoke
    check {![lw::recoveryAllowed]} "recovery can be disabled in the Preferences window"
    set ::lw::Pref(paper) A4
    set ::lw::Pref(size) 14
    check {[lw::applyDefaults]} "defaults for new documents"
    set ::lw::Pref(left) 2000
    refused {lw::applyDefaults} "margins that leave no room are refused"
    destroy .prefs
    set w2 [lw::newWindow]
    check {[dict get [lw::state $w2 page] width] == 595 && [dict get [lw::state $w2 typing] size] == 28} "a new window uses them"
    lw::destroyDoc $w2
    # Mail merge
    put $w "Dear {{Name}},"
    set f [open [file join $dir records.json] w]; puts $f {[{"Name":"Ada"},{"Name":"Alan"}]}; close $f
    set folder [lw::mailMerge $w [file join $dir records.json] $dir]
    check {[llength [glob -directory $folder *.leanwrite]] == 2} "mail merge writes one document per record"
    foreach example [lsort [glob -nocomplain -directory [file join $::lw_resources examples] *.rtf *.leanwrite]] {
        set shown [lw::openFile $example]
        update
        check {[lw::count $shown end-1c] == [lw::state $shown characters]} "draws [file tail $example]"
        lw::destroyDoc $shown
    }
    check {![llength $::lw::answers]} "every expected dialog was opened"
    lw::destroyDoc $w
}

proc lw::test::run {mode} {
    variable passed
    set dir [file join [expr {[info exists ::env(TEMP)] ? $::env(TEMP) : "/tmp"}] "leanwrite-selftest-[pid]"]
    file delete -force $dir
    file mkdir $dir
    # Keep away from the user's own settings and recovery copies.
    foreach {name folder} {XDG_CONFIG_HOME settings APPDATA settings XDG_DATA_HOME data LOCALAPPDATA data} { set ::env($name) [file join $dir $folder] }
    proc ::bgerror {message} {
        puts stderr "LeanWrite self-test failed in a callback: $message\n$::errorInfo"
        exit 1
    }
    set code [catch {
        if {$mode eq "gui"} { gui $dir } else { headless $dir }
    } message options]
    catch {file delete -force $dir}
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
