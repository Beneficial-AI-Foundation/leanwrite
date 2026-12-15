"""Run one of the SRC/TEST protocol tests on Windows: python -X utf8 run_test_windows.py TEST.py

The tests wait for the engine with select(), which Windows has only for sockets. This gives
them one that works for pipes and then runs the unchanged test.
"""
import ctypes
from ctypes import wintypes
import msvcrt
from pathlib import Path
import runpy
import select
import sys
import time


def wait_for_pipe(readers, writers, errors, timeout):
    end = time.monotonic() + timeout
    count = wintypes.DWORD()
    while True:
        for pipe in readers:
            handle = wintypes.HANDLE(msvcrt.get_osfhandle(pipe.fileno()))
            # A closed pipe is ready too: reading it gives the end of the file.
            if not ctypes.windll.kernel32.PeekNamedPipe(handle, None, 0, None, ctypes.byref(count), None) or count.value:
                return [pipe], [], []
        if time.monotonic() > end:
            return [], [], []
        time.sleep(0.001)


select.select = wait_for_pipe
sys.path.insert(0, str(Path(sys.argv[1]).parent))
runpy.run_path(sys.argv[1], run_name='__main__')
