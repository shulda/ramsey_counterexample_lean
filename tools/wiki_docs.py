"""Generate the paper index, checked names and both Markdown editions."""
from pathlib import Path
import json
import re
import sys

repo = "https://github.com/shulda/ramsey_counterexample_lean"
docs = Path("docs")
templates = docs / "wiki-src"
mirror = docs / "wiki"
mode = sys.argv[1] if len(sys.argv) > 1 else "check"
if mode not in {"check", "render", "live"}:
    sys.exit("Use check, render or live DESTINATION")
out = Path(sys.argv[2]) if mode == "live" else mirror
out.mkdir(exist_ok=True, parents=True)
decl = re.compile(r"^(?:@\[.*?\]\s+)?(?:noncomputable )?"
                  r"(theorem|def|abbrev|structure|inductive) ([\w.']+)")
index = {}
files = sorted(Path("TwoTrees").glob("*.lean"))
for file in files:
    scopes = []
    lines = file.read_text().splitlines()
    for pos, line in enumerate(lines):
        if line.startswith("namespace "):
            scopes.append(line.split()[1])
        if line.startswith("end ") and scopes and scopes[-1] == line.split()[1]:
            scopes.pop()
        match = decl.match(line)
        if not match:
            continue
        name = ".".join([*scopes, match[2]])
        if name in index:
            sys.exit(f"Duplicate declaration {name}")
        end = pos + 1
        while end < len(lines) and (not lines[end] or lines[end].startswith(" ")):
            end += 1
        while end > pos + 1 and not lines[end - 1].strip():
            end -= 1
        url = f"{repo}/blob/main/{file}#L{pos + 1}-L{end}"
        index[name] = dict(name=name, file=str(file), kind=match[1], start=pos + 1, end=end, url=url)

entries = []
names = {}
for row in (docs / "catalogue.txt").read_text().splitlines():
    if not row or row.startswith("#"):
        continue
    number, label, title, references = row.split("|")
    if any(e["label"] == label for e in entries):
        sys.exit(f"Duplicate key {label}")
    references = references.split()
    declarations = [index["TwoTrees." + n] for n in references]
    names.update(zip(references, declarations))
    entries.append(dict(reference=number, label=label, statement=title, declarations=declarations))
for label in ("thm:main", "obs:bounds", "lem:extend", "prop:strong", "prop:colours", "obs:convex"):
    if not any(e["label"] == label for e in entries):
        sys.exit(f"Missing paper label {label}")

def emit(file, value):
    if mode == "check":
        if not file.exists() or file.read_text() != value:
            sys.exit(f"Stale {file}. Run python3 tools/wiki_docs.py render")
    else:
        file.write_text(value)

if mode != "live":
    emit(docs / "theorem-map.json", json.dumps(entries, indent=2, ensure_ascii=False) + "\n")
    emit(docs / "CheckTheoremMap.lean",
         "import TwoTrees\n\n-- Generated from docs/catalogue.txt.\n" +
         "".join(f"#check {v['name']}\n" for v in names.values()))

def link(d):
    return f"[`{d['name'].removeprefix('TwoTrees.')}`]({d['url']})"

article = []
for e in entries:
    article.append(f"### {e['reference']} · `{e['label']}`\n\n{e['statement']}\n\n" +
                   " · ".join(map(link, e["declarations"])))
byfile = []
for file in files:
    refs = [link(d) for d in names.values() if d["file"] == str(file)]
    if not refs:
        sys.exit(f"No references for {file}")
    byfile.append(f"### [{file.name}]({repo}/blob/main/{file})\n\n" + " · ".join(refs))
pages = {p.stem: p.read_text() for p in templates.glob("*.md")}
if mode == "check" and {p.stem for p in mirror.glob("*.md")} != set(pages):
    sys.exit("Wiki page sets differ")
for page, src in pages.items():
    text = src.replace("{{article}}", "\n\n".join(article))
    text = text.replace("{{index}}", "\n\n".join(byfile)).replace("{{repo}}", repo)
    text = re.sub(r"\{\{lean:([\w.]+)\}\}", lambda m: link(names[m[1]]), text)
    def internal(m):
        key = m[1]
        if key not in pages:
            sys.exit(f"Unknown page {key}")
        return "(" + (f"{repo}/wiki/{key}" if mode == "live" else f"{key}.md") + ")"
    text = re.sub(r"\(wiki:([\w-]+)\)", internal, text)
    if "{{" in text or "(wiki:" in text:
        sys.exit(f"Unresolved link in {page}")
    emit(out / f"{page}.md", text)
print(f"{len(entries)} entries, {len(names)} Lean declarations, {len(files)} files, {len(pages)} pages.")
