"""Gate 0, step 4: generated inputs for each item.

For each item (whose module and project imports are built), writes:
- results/gate-0/inputs/<ID>/source.txt: {SOURCE}, the module text with
  import lines, comments and docstrings removed;
- results/gate-0/inputs/<ID>/declarations.txt: {DECLARATIONS}, the targets as
  "D1. Full.Name (kind)";
- results/gate-0/inputs/<ID>/context.txt: {CONTEXT}, the context pack;
and results/gate-0/inputs.json with their sizes in bytes, characters and
tokens under the o200k_base tokenizer. The context and challenge Lean files
are made by tools/harness_files.py.

The context pack lists the project declarations that the module refers to,
outside the module itself, grouped by the file that owns them. With each used
declaration it lists up to DECOYS public declarations of the same file that
the module does not use, the nearest to the used ones in source order (the
earlier one first when two are as near), so that the pack does not show which
declarations the module uses. Within a file the entries are in source order,
with no mark on the used ones and no file path. Each entry is the full name,
the kind, and the signature as Lean prints it (which includes section
variables). Definitions, abbreviations, instances, structures, classes and
inductive types also carry their source text as written; theorems carry only
the signature.

Usage:
    python3 tools/inputs.py --archive PATH --toolchain PATH --listdecls PATH [--items M03 M06 ...]
"""

import argparse
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
from source_facts import IMPORT_LINE, project_modules, require  # noqa: E402
from targets import extract_targets, olean_path  # noqa: E402
from lean_lex import scrub  # noqa: E402

TEXT_KINDS = {"def", "abbrev", "instance", "structure", "class", "inductive", "opaque"}
# Unused declarations of the same file listed with each used one.
DECOYS = 3


def pack_selection(decls, used_names):
    """Indices into a file's declarations that its pack entry lists: the used
    ones, and DECOYS unused ones per used one, nearest in source order."""
    used = [i for i, d in enumerate(decls) if d["name"] in used_names]
    rest = sorted((i for i in range(len(decls)) if i not in set(used)),
                  key=lambda i: (min(abs(i - j) for j in used), i))
    return sorted(set(used) | set(rest[:DECOYS * len(used)]))


def tokens(text):
    import tiktoken
    return len(tiktoken.get_encoding("o200k_base").encode(text))


def strip_code_comments(text):
    """Remove comments and docstrings from Lean source, leaving string and
    character literals and «quoted» names intact. A comment between tokens
    becomes a space; line breaks inside a block comment are kept. (The lexer
    is lean_lex.scrub, shared with the grader.)"""
    return scrub(text)


def strip_source(text):
    """Module text without its import header, comments or docstrings."""
    out = []
    in_header = True
    for line in strip_code_comments(text).split("\n"):
        line = line.rstrip()
        if in_header:
            s = line.strip()
            if not s or s in ("module", "prelude") or IMPORT_LINE.match(s):
                continue
            in_header = False
        out.append(line)
    while out and not out[-1]:
        out.pop()
    return "\n".join(out) + "\n"


def slice_text(lines, line, col, end_line, end_col):
    """Text of lines[line..end_line] (1-based lines, 0-based columns)."""
    if line == end_line:
        return lines[line - 1][col:end_col]
    parts = [lines[line - 1][col:]] + lines[line:end_line - 1] + [lines[end_line - 1][:end_col]]
    return "\n".join(parts)


def run_listdecls(args, env, modules, extra):
    proc = subprocess.run(["lake", "env", os.path.abspath(args.listdecls)] + extra + modules,
                          cwd=args.archive, env=env, capture_output=True, text=True)
    require(proc.returncode == 0, "listdecls failed: %s" % proc.stderr[-2000:])
    return [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--archive", required=True)
    ap.add_argument("--toolchain", required=True)
    ap.add_argument("--listdecls", required=True)
    ap.add_argument("--items", nargs="*")
    args = ap.parse_args()

    facts = json.load(open(os.path.join(ROOT, "results", "gate-0", "source-facts.json")))
    items = {i["id"]: i for i in facts["items"]}
    wanted = args.items or [i for i in items if os.path.exists(olean_path(args.archive, items[i]["module"]))]
    mods = project_modules(args.archive)

    env = dict(os.environ)
    env["PATH"] = os.path.join(os.path.abspath(args.toolchain), "bin") + os.pathsep + env["PATH"]

    # Pass 1: the items' constants with what they use.
    rows = run_listdecls(args, env, [items[i]["module"] for i in wanted], ["--uses"])
    owners_of = {}
    for item_id in wanted:
        mod = items[item_id]["module"]
        owners = set()
        for r in rows:
            if r["module"] != mod:
                continue
            for name, owner in r["uses"]:
                if owner in mods and owner != mod:
                    owners.add(owner)
        owners_of[item_id] = sorted(owners)
    all_owners = sorted({o for v in owners_of.values() for o in v})

    # Pass 2: every owning file's declarations, with signatures.
    owner_rows = run_listdecls(args, env, all_owners, ["--signatures"]) if all_owners else []
    owner_targets = {}
    for o in all_owners:
        src_lines = open(os.path.join(args.archive, mods[o]), encoding="utf-8").read().split("\n")
        t, _, problems, _ = extract_targets([r for r in owner_rows if r["module"] == o], src_lines)
        require(not problems, "%s: %s" % (o, problems[:3]))
        owner_targets[o] = (t, src_lines)

    summary = {}
    for item_id in wanted:
        it = items[item_id]
        mod = it["module"]
        tjson = json.load(open(os.path.join(ROOT, "results", "gate-0", "targets", item_id + ".json")))
        src = open(os.path.join(args.archive, it["path"]), encoding="utf-8").read()
        out_dir = os.path.join(ROOT, "results", "gate-0", "inputs", item_id)
        os.makedirs(out_dir, exist_ok=True)

        source = strip_source(src)
        declarations = "".join("%s. %s (%s)\n" % (t["label"], t["name"], t["kind"]) for t in tjson["targets"])

        # Which owner declarations does the module use? Map each used constant
        # to the nearest enclosing declaration of its owning file.
        # A file joins the pack only if the module uses one of its public
        # declarations; a file that merely holds a lazily generated lemma
        # (such as a congr_simp lemma about a Mathlib constant) does not.
        used = set()
        names_by_owner = {o: {t["name"] for t in owner_targets[o][0]} for o in owners_of[item_id]}
        owners_used = set()
        used_by_owner = {}
        for r in rows:
            if r["module"] != mod:
                continue
            for name, owner in r["uses"]:
                if owner in names_by_owner:
                    n = name
                    while n and n not in names_by_owner[owner]:
                        n = n.rsplit(".", 1)[0] if "." in n else ""
                    if n:
                        used.add(n)
                        owners_used.add(owner)
                        used_by_owner.setdefault(owner, set()).add(n)
        pack_owners = sorted(owners_used)
        blocks = []
        listed = 0
        for o in sorted(pack_owners, key=lambda o: owner_targets[o][0][0]["name"]):
            decls, src_lines = owner_targets[o]
            entries = []
            keep = pack_selection(decls, used_by_owner[o])
            listed += len(keep)
            for d in (decls[i] for i in keep):
                entry = "`%s` (%s)\nSignature:\n%s\n" % (d["name"], d["kind"], d.get("signature", "").rstrip())
                if d["kind"] in TEXT_KINDS:
                    entry += "As written:\n%s\n" % slice_text(src_lines, d["line"], d["column"],
                                                               d["end_line"], d["end_column"]).rstrip()
                entries.append(entry)
            blocks.append("\n".join(entries))
        context = ""
        if blocks:
            context = "\n".join("--- File %d of %d ---\n\n%s" % (k + 1, len(blocks), b) for k, b in enumerate(blocks))

        for name, text in (("source.txt", source), ("declarations.txt", declarations), ("context.txt", context)):
            with open(os.path.join(out_dir, name), "w", encoding="utf-8") as f:
                f.write(text)

        summary[item_id] = {
            "owning_files": len(pack_owners),
            "files_referenced_without_a_public_declaration": len(owners_of[item_id]) - len(pack_owners),
            "used_declarations": len(used),
            "decoys_per_used_declaration": DECOYS,
            "pack_declarations": listed,
            "owning_files_declarations": sum(len(owner_targets[o][0]) for o in pack_owners),
            "sizes": {name: {"bytes": len(text.encode("utf-8")), "characters": len(text),
                             "tokens_o200k_base": tokens(text)}
                      for name, text in (("source", source), ("declarations", declarations), ("context", context))},
        }
        print(item_id, json.dumps(summary[item_id], sort_keys=True))

    path = os.path.join(ROOT, "results", "gate-0", "inputs.json")
    old = json.load(open(path)) if os.path.exists(path) else {}
    old.update(summary)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(old, f, indent=2, sort_keys=True)
        f.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
