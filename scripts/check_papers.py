"""Check bilingual papers, optionally building both editions with Tectonic.

Run with Python 3.10+ from any directory, with an optional topic name.
These lexical checks do not expand macros, compare prose or inline mathematics,
prove results, or establish that a PDF was built from the current sources.
"""

import argparse
from itertools import zip_longest
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from xml.sax.saxutils import escape

PAPERS = Path(__file__).resolve().parents[1] / "paper"
SOURCES = ("main.tex", "main_zh.tex")
REQUIRED = (*SOURCES, "main.pdf", "main_zh.pdf", "refs.bib", "MANUSCRIPT.md", "REVIEW.md")
ARTIFACTS = (".aux", ".log", ".out", ".toc", ".bbl", ".blg", ".fls", ".fdb_latexmk",
             ".synctex", ".synctex.gz", ".xdv", ".dvi", ".bcf", ".run.xml", ".lof", ".lot")
ENV = re.compile(r"\\(begin|end)\s*\{([^{}]+)\}")
REF = re.compile(
    r"\\(label|ref|eqref|pageref|autoref|[cC]ref|[cC]ite[pt]?|parencite|textcite|nocite)"
    r"\*?\s*(?:\[[^\]]*\]\s*)*\{([^{}]+)\}"
)
DISPLAY = re.compile(
    r"(?<!\\)\\\[(.*?)\\\]|(?<!\\)\$\$(.*?)\$\$|"
    r"\\begin\s*\{(equation|align|alignat|gather|multline|eqnarray|flalign|displaymath)(\*?)\}"
    r"(.*?)\\end\s*\{\3\4\}", re.S
)


def uncomment(text: str) -> str:
    # Consume escaped characters first, including escaped percent signs.
    return re.sub(r"\\.|%[^\n]*", lambda m: "" if m[0].startswith("%") else m[0], text)


def formula(match: re.Match) -> tuple[str, ...]:
    value = next(match[i] for i in (1, 2, 5) if match[i] is not None)
    # Permit translations of plain text and punctuation at the end of a display.
    value = re.sub(r"\\text\s*\{[^{}$\\]*\}", r"\\text{}", value)
    value = value.rstrip().rstrip(".,;:。，；：")
    return tuple(re.findall(r"\\[a-zA-Z]+|\\.|[^\s]", value))


def inspect(path: Path, keys: set[str]) -> dict[str, list]:
    source = uncomment(path.read_text(encoding="utf-8-sig"))
    document = re.search(r"\\begin\s*\{document\}(.*?)\\end\s*\{document\}", source, re.S)
    if not document:
        raise ValueError(f"{path.name} lacks a complete document environment")
    body = document[1]
    if not re.search(r"\\bibliography\s*\{\s*refs\s*\}", body):
        raise ValueError(f"{path.name} must use the shared bibliography via \\bibliography{{refs}}")

    events = ENV.findall(body)
    stack = []
    for action, name in events:
        if action == "begin":
            stack.append(name)
        elif not stack or stack.pop() != name:
            raise ValueError(f"{path.name} has an unmatched end of {name}")
    if stack:
        raise ValueError(f"{path.name} has an unclosed {stack[-1]} environment")

    refs = [(cmd, key.strip()) for cmd, group in REF.findall(body) for key in group.split(",")]
    labels = [key for cmd, key in refs if cmd == "label"]
    if len(set(labels)) != len(labels):
        raise ValueError(f"{path.name} contains duplicate labels")
    for cmd, key in refs:
        if "cite" in cmd.lower():
            if key not in keys and (cmd, key) != ("nocite", "*"):
                raise ValueError(f"{path.name} cites {key!r}, missing from refs.bib")
        elif key not in labels:
            raise ValueError(f"{path.name} references undefined label {key!r}")

    displays = [formula(m) for m in DISPLAY.finditer(body)]
    return {"environment events": events, "labels and references": refs, "displays": displays}


def check(topic: Path, *, sources_only: bool = False) -> str:
    for name in REQUIRED:
        path = topic / name
        if sources_only and path.suffix == ".pdf":
            continue
        if not path.is_file() or not path.stat().st_size:
            raise ValueError(f"missing or empty file {name}")
        if path.suffix == ".pdf":
            data = path.read_bytes()
            if not data.startswith(b"%PDF-") or not data.rstrip().endswith(b"%%EOF"):
                raise ValueError(f"invalid PDF header or trailer in {name}")
        elif not path.read_text(encoding="utf-8-sig").strip():
            raise ValueError(f"{name} is blank")
    leftovers = sorted(p.name for p in topic.iterdir() if p.name.lower().endswith(ARTIFACTS))
    if leftovers:
        raise ValueError(f"remove LaTeX build artifacts: {', '.join(leftovers)}")

    bib = uncomment((topic / "refs.bib").read_text(encoding="utf-8-sig"))
    keys = re.findall(r"(?m)^\s*@[a-zA-Z]+\s*[{(]\s*([^,\s]+)\s*,", bib)
    if not keys or len(keys) != len(set(keys)):
        raise ValueError("refs.bib has no entries or contains duplicate keys")
    en, zh = (inspect(topic / source, set(keys)) for source in SOURCES)
    for field in en:
        for i, (a, b) in enumerate(zip_longest(en[field], zh[field]), start=1):
            if a != b:
                if field == "displays":
                    a, b = ("".join(x) if x is not None else "<missing>" for x in (a, b))
                raise ValueError(f"{field} differ at item {i}: EN {str(a)[:160]} / ZH {str(b)[:160]}")
    return ", ".join(f"{len(v)} {k}" for k, v in en.items())


def build(topic: Path) -> None:
    """Stage both editions. A failed compilation leaves both existing PDFs intact."""
    check(topic, sources_only=True)
    with TemporaryDirectory(prefix=".typeset-", dir=PAPERS) as tmp:
        stage = Path(tmp)
        for name in REQUIRED:
            if not name.endswith(".pdf"):
                shutil.copyfile(topic / name, stage / name)
        env = os.environ.copy()
        if os.name == "nt" and not env.get("FONTCONFIG_FILE"):
            fonts = Path(env["WINDIR"]) / "Fonts"
            config = stage / "fonts.conf"
            config.write_text(
                f"<fontconfig><dir>{escape(fonts.as_posix())}</dir>"
                f"<cachedir>{escape(stage.as_posix())}/cache</cachedir></fontconfig>",
                encoding="utf-8",
            )
            env["FONTCONFIG_FILE"] = str(config)
        out = stage / "out"
        out.mkdir()
        for name in SOURCES:
            subprocess.run(
                ["tectonic", "--untrusted", "--keep-logs", "--outdir", "out", name],
                cwd=stage, env=env, check=True,
            )
            stem = Path(name).stem
            log = (out / (stem + ".log")).read_text(encoding="utf-8", errors="replace")
            problem = re.search(
                r"(?im)^.*(?:undefined (?:references|citations)|multiply defined|"
                r"undefined on input line|missing character:|overfull \\[hv]box).*$", log,
            )
            if problem:
                raise ValueError(f"{name}: {problem[0]}")
            (out / (stem + ".pdf")).replace(stage / (stem + ".pdf"))
        check(stage)
        for name in SOURCES:
            pdf = Path(name).with_suffix(".pdf")
            (stage / pdf).replace(topic / pdf)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("topic", nargs="?", help="directory name under paper/, e.g. elliott")
    parser.add_argument("--build", action="store_true",
                        help="compile and replace both PDFs after validation")
    args = parser.parse_args()
    if not PAPERS.is_dir():
        parser.error("paper/ directory not found")
    topics = sorted(p for p in PAPERS.iterdir() if p.is_dir() and not p.name.startswith(".")
                    and (args.topic is None or args.topic == p.name))
    if not topics:
        parser.error("no matching topic under paper/")
    failed = False
    for topic in topics:
        try:
            if args.build:
                build(topic)
            print(f"PASS {topic.name}: {check(topic)}")
        except (OSError, ValueError, subprocess.CalledProcessError) as exc:
            print(f"FAIL {topic.name}: {exc}", file=sys.stderr)
            failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
