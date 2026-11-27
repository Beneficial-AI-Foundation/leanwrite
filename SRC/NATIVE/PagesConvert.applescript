on run args
    set operation to item 1 of args
    set sourceFile to POSIX file (item 2 of args)
    set destinationFile to POSIX file (item 3 of args)
    tell application "/Applications/Pages.app"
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
end run
