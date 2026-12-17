on run args
    set operation to item 1 of args
    set sourceFile to POSIX file (item 2 of args)
    set destinationFile to POSIX file (item 3 of args)
    -- "cleanup" closes a working document that an interrupted conversion left open.
    if operation is "cleanup" then
        with timeout of 10 seconds
            tell application "/Applications/Pages.app"
                -- Pages may show the working copy with or without its file extension.
                repeat with shownName in {item 4 of args, (item 4 of args) & ".docx", (item 4 of args) & ".pages"}
                    repeat 4 times
                        try
                            close (first document whose name is (shownName as text)) saving no
                        on error
                            exit repeat
                        end try
                    end repeat
                end repeat
            end tell
        end timeout
        return
    end if
    with timeout of 590 seconds
        tell application "/Applications/Pages.app"
            launch
            set workingDocument to open sourceFile
            try
                if operation is "import" then
                    export workingDocument to destinationFile as Microsoft Word
                else
                    save workingDocument in destinationFile
                end if
                close workingDocument saving no
            on error errorMessage number errorNumber
                try
                    close workingDocument saving no
                end try
                error errorMessage number errorNumber
            end try
        end tell
    end timeout
end run
