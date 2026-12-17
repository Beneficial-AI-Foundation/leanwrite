#!/usr/bin/env python3
"""Exercise the actual C-backend executable across its JSON boundary."""
import json
import random
import select
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
checks = 0


def check(condition, name):
    global checks
    assert condition, name
    checks += 1
    print(f"PASS: {name}")


class Core:
    def __init__(self):
        self.process = subprocess.Popen(
            [str(ROOT / ".lake/build/bin/leanwriteCore")],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, encoding="utf-8", bufsize=1,
        )

    def raw(self, line):
        self.process.stdin.write(line + "\n")
        self.process.stdin.flush()
        ready, _, _ = select.select([self.process.stdout], [], [], 15)
        assert ready, "Lean core response timed out"
        line = self.process.stdout.readline()
        assert line, "Lean core stopped unexpectedly"
        return json.loads(line)

    def call(self, op, **args):
        reply = self.raw(json.dumps(dict(op=op, **args), ensure_ascii=False))
        assert reply["ok"], reply
        return reply

    def close(self):
        self.process.stdin.close()
        self.process.wait(timeout=5)
        assert self.process.returncode == 0
        assert not self.process.stderr.read()


def text(state):
    return "".join(run["text"] for run in state["runs"])


def style(**changes):
    result = dict(bold=False, italic=False, underline=False, strike=False, position=0,
                  highlight=0, font="Helvetica",
                  size=24, color="auto", colorSpace="srgb", alignment="left", indent=0,
                  firstIndent=0, rightIndent=0, lineSpacing=240, lineMultiple=True,
                  spaceBefore=0, spaceAfter=0, list=0)
    result.update(changes)
    return result


def glyphs(state):
    return [(char, run["style"]) for run in state["runs"] for char in run["text"]]


def stage2(core):
    core.call("new")
    body = "One café\nONE café\n😀 one"
    core.call("replace", first=0, last=0, text=body)
    core.call("select", first=1, last=3)
    core.call("setStyle", font="Times New Roman", size=33, color="#AABBCC")
    decorated = core.call("state")
    check(glyphs(decorated)[1][1] == style(font="Times New Roman", size=33, color="#aabbcc"),
          "font, half-point size and RGB color apply only to selection")
    core.call("select", first=0, last=0)
    found = core.call("find", query="one", caseSensitive=False)
    check(found["found"] and found["matchCount"] == 3 and (found["first"], found["last"]) == (0, 3),
          "case-insensitive search crosses a font/color run boundary")
    found = core.call("find", query="one", caseSensitive=False)
    check(found["first"] == body.index("ONE"), "Find Next advances to the next match")
    found = core.call("find", query="one", caseSensitive=False, backwards=True)
    check(found["first"] == 0, "Find Previous returns to the previous match")
    found = core.call("find", query="one", caseSensitive=False, backwards=True)
    check(found["first"] == body.index("one"), "Find Previous wraps to final match")
    missing = core.call("find", query="missing")
    check(not missing["found"] and missing["matchCount"] == 0 and missing["runs"] == decorated["runs"],
          "unsuccessful search does not change document contents")
    replaced = core.call("replaceAll", query="one", replacement="two", caseSensitive=False)
    check(replaced["replaced"] == 3 and text(replaced) == "two café\ntwo café\n😀 two",
          "Replace All changes matches across styles and paragraphs")
    check(core.call("undo")["runs"] == decorated["runs"], "Replace All is one undoable edit with exact style restoration")
    core.call("select", first=4, last=8)
    before = core.call("state")
    unmatched = core.call("replaceMatch", query="one", replacement="bad")
    check(unmatched["replaced"] == 0 and unmatched["runs"] == before["runs"],
          "Replace matches selection before editing")
    matched = core.call("replaceMatch", query="café", replacement="tea")
    check(matched["replaced"] == 1 and text(matched).startswith("One tea\n"),
          "Replace current matching selection")

    core.call("new")
    core.call("replace", first=0, last=0, text="first\nsecond\nthird")
    core.call("select", first=2, last=6)
    para = core.call("paragraph", alignment="right", indent=720, firstIndent=-360,
                     rightIndent=240, lineSpacing=360, spaceBefore=120, spaceAfter=80)
    gs = glyphs(para)
    check(all(s["alignment"] == "right" for _, s in gs[:6]) and gs[6][1]["alignment"] == "left",
          "paragraph formatting expands selection without touching next paragraph at boundary")
    exported = core.call("export")["rtf"]
    check(core.call("open", rtf=exported)["runs"] == para["runs"],
          "alignment, hanging indent, right indent and spacing survive RTF round trip")

    core.call("select", first=0, last=12)
    listed = core.call("list", kind="bullet")
    check(text(listed) == "•\tfirst\n•\tsecond\nthird", "bulleted list affects only selected paragraphs")
    check(core.call("undo")["runs"] == para["runs"], "list construction undoes as one complete edit")
    core.call("select", first=0, last=12)
    numbered = core.call("list", kind="number")
    check(text(numbered) == "1.\tfirst\n2.\tsecond\nthird", "numbered list creates sequential visible markers")
    unlisted = core.call("list", kind="none")
    check(text(unlisted) == "first\nsecond\nthird", "remove list preserves paragraph text")

    core.call("select", first=0, last=5)
    core.call("setStyle", font="Courier", size=38, color="#336699")
    core.call("format", kind="bold")
    clipboard = core.call("exportSelection")
    check(clipboard["text"] == "first" and clipboard["rtf"].isascii(),
          "rich clipboard exports only selection as plain text and ASCII RTF")
    end = len("first\nsecond\nthird")
    core.call("select", first=end, last=end)
    pasted = core.call("pasteRtf", first=end, last=end, rtf=clipboard["rtf"])
    check(text(pasted) == "first\nsecond\nthirdfirst" and
          all(s["font"] == "Courier" and s["size"] == 38 and s["color"] == "#336699" and s["bold"]
              for _, s in glyphs(pasted)[-5:]), "rich paste preserves selected inline styles")
    check(text(core.call("undo")) == "first\nsecond\nthird", "rich paste undoes in one step")

    second = Core()
    try:
        second.call("replace", first=0, last=0, text="Another document")
        second.call("saved")
        check(text(core.call("state")) == "first\nsecond\nthird" and
              text(second.call("state")) == "Another document" and not second.call("state")["dirty"],
              "independent document engines isolate contents, histories and saved state")
    finally:
        second.close()

    stable = core.call("state")
    invalid = [dict(op="setStyle", size=0), dict(op="setStyle", color="purple"),
               dict(op="setStyle", font="bad\nname"), dict(op="paragraph", alignment="diagonal"),
               dict(op="paragraph", firstIndent=-14401), dict(op="find", query=""),
               dict(op="replaceAll", query="", replacement="x"),
               dict(op="pasteRtf", first=0, last=0, rtf=r"{\rtf1{\pict 00}}")]
    for request in invalid:
        assert not core.raw(json.dumps(request))["ok"], request
        assert core.call("state") == stable, request
    check(True, "invalid Stage 2 requests preserve document, selections, styles and history")

    core.call("new")
    core.call("replace", first=0, last=0, text="École école aaaa a.b")
    core.call("select", first=0, last=0)
    check(core.call("find", query="école", caseSensitive=False)["matchCount"] == 2,
          "simple Unicode lowercase search handles accented characters")
    check(core.call("replaceAll", query="aa", replacement="x")["replaced"] == 2,
          "Replace All uses nonoverlapping original matches")
    literal = core.call("replaceAll", query="a.b", replacement="literal")
    check(literal["replaced"] == 1 and text(literal).endswith("literal"),
          "search strings are literal, including regular-expression punctuation")

    fixture_dir = ROOT / "SRC/TEST/rtf_fixtures"
    expected = json.loads((fixture_dir / "cocoa-stage2.expected.json").read_text())
    imported = core.call("open", rtf=(fixture_dir / "cocoa-stage2.rtf").read_bytes().decode("latin1"))
    assert text(imported) == expected["text"]
    for i, (_, properties) in enumerate(glyphs(imported)):
        values = expected["firstFourCharacters"] if i < 4 else expected["remainingCharacters"]
        assert all(properties[k] == v for k, v in values.items()), (i, properties, values)
        assert all(properties[k] == v for k, v in expected["allCharacters"].items()), (i, properties)
    check(True, "independent Cocoa fixture matches expected typography, color and every paragraph property")
    serialized = core.call("export")["rtf"]
    check(core.call("open", rtf=serialized)["runs"] == imported["runs"],
          "independent rich fixture survives normalized Lean RTF round trip")


def main():
    core = Core()
    try:
        empty = core.call("state")
        check(empty["characters"] == 0 and not empty["dirty"], "clean initial state")
        check(not core.raw("{broken json")["ok"], "malformed JSON returns an error")
        check(not core.raw("[]")["ok"], "wrong JSON type returns an error")
        check(core.call("state") == empty, "protocol failures leave state intact")

        rng = random.Random(261117)
        expected = ""
        saved = ""
        alphabet = "abc é€😀界\n\t{}\\́"
        for step in range(400):
            a, b = sorted((rng.randrange(len(expected) + 1), rng.randrange(len(expected) + 1)))
            added = "".join(rng.choice(alphabet) for _ in range(rng.randrange(12)))
            before = core.call("state")
            after = core.call("replace", first=a, last=b, text=added)
            changed = expected[:a] + added + expected[b:]
            assert text(after) == changed, (step, after, changed)
            assert after["characters"] == len(changed)
            assert after["first"] == after["last"] == a + len(added)
            assert after["dirty"] == (changed != saved)
            if changed != expected:
                undone = core.call("undo")
                assert undone["runs"] == before["runs"]
                assert (undone["first"], undone["last"], undone["typing"]) == (
                    before["first"], before["last"], before["typing"])
                assert core.call("redo")["runs"] == after["runs"]
            expected = changed
            if step % 19 == 0:
                saved = expected
                assert not core.call("saved")["dirty"]
            if step % 31 == 0:
                exported = core.call("export")["rtf"]
                assert exported.isascii()
                saved = expected
                assert text(core.call("open", rtf=exported)) == expected
        check(True, "400 seeded Unicode edit sequences checked against Python string operations")
        check(True, "undo/redo restores text, selections, styles; saved content determines dirty state")

        core.call("new")
        core.call("replace", first=0, last=0, text="alpha\nbeta😀")
        core.call("select", first=2, last=9)
        core.call("format", kind="bold")
        core.call("format", kind="italic")
        styled = core.call("format", kind="underline")
        check(styled["runs"] == [
            {"text": "al", "style": style()},
            {"text": "pha\nbet", "style": style(bold=True, italic=True, underline=True)},
            {"text": "a😀", "style": style()},
        ], "exact formatting runs across a paragraph boundary")
        exported = core.call("export")["rtf"]
        assert core.call("open", rtf=exported)["runs"] == styled["runs"]
        check(True, "formatted Unicode RTF round trip through executable")
        core.call("select", first=2, last=9)
        plain = core.call("format", kind="bold")
        check(not plain["runs"][1]["style"]["bold"] and plain["runs"][1]["style"]["italic"],
              "removing bold preserves other styles")

        stable = core.call("state")
        invalid = [
            dict(op="replace", first=-1, last=0, text="x"),
            dict(op="replace", first=50, last=50, text="x"),
            dict(op="select", first=5, last=1),
            dict(op="replace", first=0, last=0, text="\x00"),
            dict(op="open", rtf=r"{\rtf1{\pict 00}}"),
            dict(op="open", rtf=r"{\rtf1\fs999 big}"),
            dict(op="open", rtf=r"{\rtf1\trowd table}"),
            dict(op="open", rtf=r"{\rtf1\v hidden}"),
            dict(op="format", kind="magenta"),
        ]
        for request in invalid:
            assert not core.raw(json.dumps(request))["ok"]
            assert core.call("state") == stable
        check(True, "invalid edits and unsupported imports preserve complete current state")

        # Mutation fuzzing checks process survival and transactionality. Accepted
        # mutations must still serialize to a supported, readable document.
        seed = r"{\rtf1\ansi a{\b bold}\par \u233?}"
        for _ in range(250):
            i = rng.randrange(len(seed))
            mutated = seed[:i] + rng.choice("{}\\*0123xyz\n") + seed[i + 1:]
            previous = core.call("state")
            reply = core.raw(json.dumps(dict(op="open", rtf=mutated)))
            if not reply["ok"]:
                assert core.call("state") == previous
            else:
                rtf = core.call("export")["rtf"]
                assert core.call("open", rtf=rtf)["runs"] == reply["runs"]
        check(True, "250 seeded malformed-RTF mutations: no crashes or partial loads")

        core.call("new")
        before_limit = core.call("state")
        compact = r"{\rtf1 " + ("x" * 10000001) + "}"
        huge = core.raw(json.dumps(dict(op="open", rtf=compact)))
        check(not huge["ok"] and core.call("state") == before_limit,
              "imports exceeding the character limit rejected transactionally")
        big = core.call("replace", first=0, last=0, text="x" * 10000000)
        check(big["characters"] == 10000000, "10-million-character plain document handled by native executable")
        too_many = core.raw(json.dumps(dict(op="replace", first=0, last=0, text="x")))
        check(not too_many["ok"] and core.call("state")["characters"] == 10000000,
              "character-limit failure preserves document")
        stage2(core)
        print(f"All {checks} protocol integration groups passed.")
    finally:
        core.close()


if __name__ == "__main__":
    main()
