#!/usr/bin/env python3
"""Finite save/reload checks and scope witnesses, NOT universal file proofs.

Uses the real C-backend core and temporary local files. This exercises the core
codecs and Python file I/O, not the Objective-C save dialogs or disk-failure path.
Run from the repository with: python3 SRC/TEST/guarantees.py
"""
import json
from pathlib import Path
import tempfile

from integration import Core, glyphs, text


def main():
    root = Path(__file__).resolve().parents[2]
    core = Core()
    try:
        with tempfile.TemporaryDirectory(prefix="leanwrite-roundtrip-", dir=root / "tmp") as folder:
            folder = Path(folder)
            core.call("replace", first=0, last=0, text="Hello café Ελληνικά 中文 😀 𝄞\nSecond paragraph\tend")
            core.call("select", first=0, last=5)
            core.call("setStyle", font="Times New Roman", size=33, color="#336699", bold=True)
            before = core.call("paragraph", alignment="right", spaceAfter=120)
            rtf = folder / "styled.rtf"
            rtf.write_bytes(core.call("export")["rtf"].encode("ascii"))
            core.call("new")
            reopened = core.call("open", rtf=rtf.read_bytes().decode("latin1"))
            assert glyphs(reopened) == glyphs(before), "RTF changed text or glyph styling"
            print("PASS: selected Unicode/styled RTF sample survives disk write/read")

            core.call("page", header="Chapter", footer="Local round-trip sample")
            core.call("select", first=1, last=4)
            before = core.call("annotate", kind="comment", text="Keep this note")
            original = core.call("exportNative")["file"]
            native = folder / "structured.leanwrite"
            native.write_text(json.dumps(original, ensure_ascii=False), encoding="utf-8")
            core.call("new")
            reopened = core.call("openNative", file=json.loads(native.read_text(encoding="utf-8")))
            assert core.call("exportNative")["file"] == original, "Native persistent data changed"
            assert glyphs(reopened) == glyphs(before), "Native glyph content changed"
            assert (before["first"], before["last"]) == (1, 4)
            assert (reopened["first"], reopened["last"]) == (0, 0)
            assert before["canUndo"] and not reopened["canUndo"]
            print("PASS: selected native sample preserves persistent content; selection/history reset")

            original_bytes = b"{\\rtf1\\ansi A}"
            original_file = folder / "original.rtf"
            original_file.write_bytes(original_bytes)
            core.call("open", rtf=original_file.read_bytes().decode("latin1"))
            rewritten = core.call("export")["rtf"].encode("ascii")
            assert rewritten != original_bytes, "Expected the writer's canonical representation"
            assert text(core.call("open", rtf=rewritten.decode("ascii"))) == "A"
            print("PASS: RTF preserves sample text while changing original file bytes")
    finally:
        core.close()
    print("3 finite checks passed. No whole-file universal theorem or whole-app safety claim.")


if __name__ == "__main__":
    main()
