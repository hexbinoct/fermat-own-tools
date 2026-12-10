"""Generate the tables behind the list of small units at 17.

    python3 tools/gen_eight_units.py

writes `Fermat/Seventeen/Eight/UnitTab{1,2a,2b,3a,3b,4,All}.lean` from the certificate of
`experiments/path_x_units_cert.py`. The check itself is `Fermat/Seventeen/Eight/UnitCheck.lean`
(written by hand). Change this generator, not its output.

A block is a pair `(x0, x1)` of first components, `1 ≤ x0 ≤ 4`, `|x1| ≤ x0`. For each block:
the table of the canonical units in it (a canonical number has `x0 = max |x_i|`), cut into
parts of at most 50 lines, each part checked by the kernel; and the search below the block,
checked by the kernel in one piece or, for the larger blocks, one piece per third component
(a kernel computation keeps its memory until the declaration ends).
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "experiments"))
import path_x_units_cert as C

OUT = os.path.join(HERE, "..", "Fermat", "Seventeen", "Eight")
NS = "Fermat.Seventeen.Eight"
PART = 50
BIG = 350
FILES = {"1": [1], "2a": [2], "2b": [2], "3a": [3], "3b": [3], "4": [4]}


def nm(a):
    return f"m{-a}" if a < 0 else str(a)


def lit(a):
    return str(a)


def r8(x):
    return "⟨" + ", ".join(lit(a) for a in x) + "⟩"


def entry(x, sg, e):
    return f"⟨{r8(x)}, {'true' if sg < 0 else 'false'}, " + ", ".join(lit(a) for a in e) + "⟩"


def table_def(name, doc, rows):
    L = [f"/-- {doc} -/", f"def {name} : List Entry := ["]
    L.append(",\n".join("  " + entry(*r) for r in rows))
    L[-1] += "]"
    return L


def main():
    d = C.certificate(verbose=False)
    table, red, shw, can, norms = d["table"], d["red"], d["shift"], d["can"], d["norms"]
    R = C.R
    # small leaves per (x0, x1, x2)
    cnt = {}
    for x in can:
        cnt[x[:3]] = cnt.get(x[:3], 0) + 1
    blocks = [(a, b) for a in range(1, 5) for b in range(-a, a + 1)]
    by_block = {bl: [t for t in table if t[0][:2] == bl] for bl in blocks}
    assert sum(len(v) for v in by_block.values()) == len(table)
    file_of = {}
    for a, b in blocks:
        if a == 1:
            file_of[(a, b)] = "1"
        elif a == 4:
            file_of[(a, b)] = "4"
        else:
            file_of[(a, b)] = f"{a}a" if b <= (0 if a == 2 else 1) else f"{a}b"
    texts = {f: [] for f in FILES}
    stats = {f: 0 for f in FILES}
    for a, b in blocks:
        f = file_of[(a, b)]
        L = texts[f]
        rows = by_block[(a, b)]
        tname = f"tab_{nm(a)}_{nm(b)}"
        small = sum(cnt.get((a, b, c), 0) for c in range(-a, a + 1))
        stats[f] += small
        # the table, in parts
        parts = [rows[i:i + PART] for i in range(0, len(rows), PART)] or [[]]
        if len(parts) == 1:
            L += table_def(tname, f"The {len(rows)} canonical units with `x0 = {a}`, `x1 = {b}`.", rows)
            L += ["", f"theorem {tname}_ok : entriesOK {tname} = true := by", "  decide +kernel", ""]
        else:
            for i, p in enumerate(parts):
                L += table_def(f"{tname}_p{i}", f"Canonical units with `x0 = {a}`, `x1 = {b}`, part {i + 1} of {len(parts)}.", p)
                L += ["", f"theorem {tname}_p{i}_ok : entriesOK {tname}_p{i} = true := by", "  decide +kernel", ""]
            L += [f"/-- The {len(rows)} canonical units with `x0 = {a}`, `x1 = {b}`. -/",
                  f"def {tname} : List Entry :=",
                  "  " + " ++ ".join(f"{tname}_p{i}" for i in range(len(parts))), "",
                  f"theorem {tname}_ok : entriesOK {tname} = true := by",
                  f"  simp only [{tname}, entriesOK_append, "
                  + ", ".join(f"{tname}_p{i}_ok" for i in range(len(parts))) + ", Bool.and_self]", ""]
        # the search
        rn = {1: "rng_one", 2: "rng_two", 3: "rng_three", 4: "rng_four"}[a]
        bname = f"blk_{nm(a)}_{nm(b)}"
        if small <= BIG:
            L += [f"/-- The block `x0 = {a}`, `x1 = {b}`: {small} numbers with `T ≤ 136`. -/",
                  f"theorem {bname} : chk3all {tname} {lit(a)} ({lit(b)}) (rng {a}) = true := by",
                  "  decide +kernel", ""]
        else:
            subs = []
            for c in range(-a, a + 1):
                sname = f"ok_{nm(a)}_{nm(b)}_{nm(c)}"
                subs.append(sname)
                L += [f"/-- `x0 = {a}`, `x1 = {b}`, `x2 = {c}`: {cnt.get((a, b, c), 0)} numbers with `T ≤ 136`. -/",
                      f"theorem {sname} : chk3 {tname} {lit(a)} ({lit(b)}) ({lit(c)}) = true := by",
                      "  decide +kernel", ""]
            L += [f"/-- The block `x0 = {a}`, `x1 = {b}`: {small} numbers with `T ≤ 136`. -/",
                  f"theorem {bname} : chk3all {tname} {lit(a)} ({lit(b)}) (rng {a}) = true := by",
                  f"  simp only [{rn}, chk3all, " + ", ".join(subs) + ", Bool.and_self]", ""]
    for f, L in texts.items():
        bl = [bb for bb in blocks if file_of[bb] == f]
        head = [f"import {NS}.UnitCheck", "", "/-!",
                f"# Small units at 17: the blocks {', '.join(str(b) for b in bl)}", "",
                "Generated by `tools/gen_eight_units.py`; change the generator, not this file.", "",
                "For each block `(x0, x1)`: the table of its canonical units as signed products of powers",
                "of `η₂, …, η₈`, checked by the kernel, and the search below the block",
                f"(`UnitCheck.lean`), checked by the kernel. {stats[f]} numbers with `T ≤ 136` in this file.",
                "-/", "", "set_option maxRecDepth 1000000", "set_option Elab.async false", "",
                f"namespace {NS}", ""]
        with open(os.path.join(OUT, f"UnitTab{f}.lean"), "w") as fh:
            fh.write("\n".join(head + L + [f"end {NS}"]) + "\n")
    # the file that puts everything together
    L = [f"import {NS}.UnitTab{f}" for f in FILES]
    L += ["", "/-!", "# Small units at 17: all blocks, the reducing units, the conjugates of the `η_k`", "",
          "Generated by `tools/gen_eight_units.py`; change the generator, not this file.", "",
          "* `blocks`, `blocks_ok`: the 24 blocks `(x0, x1)` with their tables; every table is correct",
          "  and every block is settled.",
          "* `redTab`, `redTab_ok`: the 56 reducing units (seven units and their conjugates) as signed",
          "  products of powers of `η₂, …, η₈`.",
          "* `shTab`, `shTab_ok`: the conjugates `sh η_k` as such products.",
          "-/", "", "set_option maxRecDepth 1000000", "set_option Elab.async false", "",
          f"namespace {NS}", "",
          "/-- The blocks with their tables. -/",
          "def blocks : List (Int × Int × List Entry) := ["]
    L.append(",\n".join(f"  ({lit(a)}, {lit(b)}, tab_{nm(a)}_{nm(b)})" for a, b in blocks) + "]")
    L += ["", "theorem blocks_ok : chk2all blocks = true := by",
          "  simp only [blocks, chk2all, "
          + ", ".join(f"tab_{nm(a)}_{nm(b)}_ok, blk_{nm(a)}_{nm(b)}" for a, b in blocks)
          + ", Bool.and_self]", ""]
    L += table_def("redTab", "The 56 reducing units: `s_1, …, s_7`, each followed by its seven conjugates.",
                   [(x, sg, e) for i, j, x, sg, e in red])
    L += ["", "theorem redTab_ok : entriesOK redTab = true := by", "  decide +kernel", ""]
    L += table_def("shTab", "The conjugates of `η₂, …, η₈`.",
                   [(R.sh(C.ETA[a - 2]), sg, e) for a, sg, e in shw])
    L += ["", "theorem shTab_ok : entriesOK shTab = true := by", "  decide +kernel", "", f"end {NS}"]
    with open(os.path.join(OUT, "UnitTabAll.lean"), "w") as fh:
        fh.write("\n".join(L) + "\n")
    print("numbers with T <= 136 per file:", stats, " units:", len(table))
    print("blocks split by x2:", [(a, b) for a, b in blocks
                                    if sum(cnt.get((a, b, c), 0) for c in range(-a, a + 1)) > BIG])
    print("largest piece:", max(max(cnt.values()), 0))


if __name__ == "__main__":
    main()
