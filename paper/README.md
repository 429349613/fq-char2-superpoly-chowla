# Bilingual papers

| Topic | Read | Derivation and checks |
| --- | --- | --- |
| Sharp multiplicative correlations in characteristic two | [English](elliott/main.pdf) · [中文](elliott/main_zh.pdf) | [推导手稿](elliott/MANUSCRIPT.md) · [Verification](elliott/REVIEW.md) |

## Rebuild

Install Python 3.10 or newer and Tectonic. The first build may download TeX packages. The Chinese edition uses the Windows Song, Hei, Kai and FangSong fonts where available, with Fandol as a fallback. Run these commands at the repository root.

```sh
python -I -B scripts/check_papers.py --build elliott
python -I -B scripts/check_papers.py
```

The first command typesets both editions in a temporary directory and replaces the PDFs after both pass. Omit `elliott` to rebuild every topic. The second command checks existing files without compiling. The checker compares environment order, labels, references, citations and displayed mathematics. It allows translations in plain `\text{...}` and ignores terminal punctuation in displays. It does not parse arbitrary TeX or verify the meaning of the prose. Check inline mathematics and translated conditions directly.

## Sources and verification

Each topic directory contains a derivation in `MANUSCRIPT.md`, two LaTeX sources and their PDFs, a shared `refs.bib`, and a `REVIEW.md` listing the checks performed. The review record distinguishes the written argument, the statements checked in Lean, and the finite computations.
