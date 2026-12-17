# Working on this project

This is an open-ended research project: how far toward Fermat's Last Theorem can one get with
tools Fermat had, and what does that say about his claim? It has no end date.

## To continue the work

1. Read `JOURNAL.md` ("Where things stand" and the last few log entries) and `QUEUE.md` (the
   open directions and, under each, the concrete things still to be tried). That is the state
   of the project.
2. Take the next item from `QUEUE.md` (or the one the user names). If a new idea comes up, add
   it to `QUEUE.md` first.
3. After each round: add a dated entry to `JOURNAL.md` (what was tried, the result, where the
   evidence is, what it changes); remove from `QUEUE.md` what was tried and add what came up
   (a closed direction gets one line under "Closed directions" in `JOURNAL.md`); run the
   build, commit, and push to `origin`.
4. When a run has something worth telling, add an entry to the public log (see below).

## Rules

- Do not propose ending or wrapping up the project. When a direction closes, move to the next.
- Derive each route from scratch, as if nobody had said it was impossible. Go the extra mile
  before abandoning one. Then report honestly where it stops; failures are logged as carefully
  as successes. Say when a result is classical.
- Everything claimed as proved must pass `lake build` with no `sorry` and only the standard
  axioms. Mark computed and recalled facts as such.
- Keep `README.md` in step with the results.
- No CI workflow files. Check locally before pushing.
- Commit with the repository owner's GitHub no-reply address, not a personal email.

## The public log (`docs/`)

`docs/` is a small Jekyll site, published by GitHub Pages from the branch `main` (folder
`/docs`, no workflow file). It is the informal companion to `JOURNAL.md`: one entry per run
of work, in the first person, for a reader who will not open the Lean files.

- One file per entry: `docs/_posts/YYYY-MM-DD-short-title.md`, with `layout: post`, `title`,
  `date`, `journal` (the journal entries it covers) and a one-sentence `summary`.
- Use whichever of these sections the run actually supports, under headings that fit, and
  leave out the ones it does not: the short version (with a before/after table when a
  frontier moved); what was fascinating; what the project believed before and no longer
  does; the moment it turned, if there was one; what went wrong on the way; whether any of
  it is new; where to look next; how the work was done; where to find the proofs.
- Same honesty rules as the journal: say when a result is classical, mark computed and
  recalled facts, report failures, and do not call something a breakthrough unless it is.
  About "what I did not know before", say only what the record shows (what the journal
  claimed or a plan assumed), not claims about the model's prior knowledge.
- Keep the table "Where things stand" in `docs/index.md` in step with `README.md`.
- No double braces in the text (Jekyll reads them as templates). Check with
  `jekyll build -s docs -d <scratch dir>` where Jekyll is installed
  (`gem install jekyll -v 3.10.0 kramdown-parser-gfm`).
- The entry goes live when it reaches `main`.

## Environment

Lean 4 and Mathlib run in a Docker container; PARI/GP is installed in it too.

```
python tools/dk.py up                 # build image, start container
python tools/dk.py sh "lake update"   # first time on a machine: fetch Mathlib and its cache
python tools/dk.py build              # default build (everything but the three large certificate sets)
python tools/dk.py build Fermat FermatHeavy   # everything
python tools/dk.py lean <file>        # check one file
python tools/dk.py sh "gp -q experiments/<file>.gp < /dev/null"
```

Where Docker is not available (for example a cloud session), run the same things natively:
`bash tools/setup_native.sh` installs `elan` if it is missing, fetches Mathlib's compiled files
and runs the default build (`bash tools/setup_native.sh all` for everything). After that put `$HOME/.elan/bin` on the `PATH` and use `lake build`,
and `lake env lean <file>` for one file. PARI/GP comes from the system packages (`pari-gp`). If
`lake` hangs without printing anything (seen after a cloud session was restored), run it with
`UV_USE_IO_URING=0`; the script sets it.

There are two build targets. `lake build` checks `Fermat.lean`: everything except the three
large sets of certificates (19 on the full system, 29 and 31) and the two frontier files that
rest on them. It takes about an hour and a half on a new machine after the downloads
(estimated: fifty minutes were measured before 41 and 43 were added; the unit
search for 19, the two main files for 17 and 19 and the files for 23, 29, 31, 37, 41 and 43
are most of it; the table of primes for 31 alone is twelve minutes of processor time, the
one for 37 forty-three, the ones for 41 and 43 ten and thirty-six, and the three files
`{ThirtySeven/Eighteen,FortyOne/Twenty,FortyThree/TwentyOne}/Principal.lean` need 9 GB of
memory each: on a machine with less than 32 GB build them one after the other first, as
`tools/setup_native.sh` does). `lake build Fermat FermatHeavy` checks everything (about two
hours, 15 GB compiled); the
list of what is left out of the default is in `FermatHeavy.lean`. A claim counts as proved
when the target that contains it passes. Run the second target before pushing any change to
`Fermat/{Nineteen,TwentyNine,ThirtyOne}/`, to their generators, or to the files under
`Fermat/Kummer/` they import; otherwise the default target is enough. Never regenerate or
rebuild the tables of 37, 41 and 43 (`ThirtySeven/Eighteen/Prime*.lean`,
`FortyOne/Twenty/Prime*.lean`, `FortyThree/TwentyOne/Prime*.lean`) without need: the search
for the numbers of 37 takes fifty minutes and the kernel checks forty-three, ten and
thirty-six.
Files under `Fermat/CaseI/Range_*.lean`, `Fermat/CaseIMillion/`, `Fermat/GermainPlan/Lists.lean`,
`Fermat/Zeta11/{Basic,Conj,Norm,Amgm,Lambda}.lean`, `Fermat/{Thirteen,Seventeen,Nineteen}/`
(except `Nineteen/Frontier.lean` and the hand-written files under `Thirteen/Six/`,
`Seventeen/Eight/` and `Nineteen/Nine/`),
`Fermat/Thirteen/Six/{CellUnits,Cells*,CellsAll}.lean`,
`Fermat/Seventeen/Eight/{Core,UnitTab*,Main}.lean`,
`Fermat/Nineteen/Nine/{Core,UnitCheck,UnitReds,UnitTab*,Main}.lean` and
`Fermat/{TwentyThree,TwentyNine,ThirtyOne,ThirtySeven,FortyOne,FortyThree}/` (except
`ThirtyOne/Frontier.lean`, `TwentyThree/Eleven/{Principal,Frontier}.lean`,
`TwentyNine/Fourteen/{Principal,Frontier}.lean`, `ThirtyOne/Fifteen/Frontier.lean`,
`ThirtySeven/Eighteen/Frontier.lean`, `FortyOne/Twenty/Frontier.lean` and
`FortyThree/TwentyOne/Frontier.lean`) are
generated
by the scripts in `tools/`; change the generator, not the output. Do not run two `lake env lean`
checks at once in a cloud session: each loads all of Mathlib and one gets killed for memory. Write `.gp` files with an
editor, not a shell heredoc (backslash comments get mangled).

Run `lake env lean --run tools/Audit.lean --table <theorem>` on every new proof that is
claimed to use whole numbers only; put `attribute [-instance] NormMulClass.toNoZeroDivisors`
at the top of such files when they import all of Mathlib (twice the real numbers came in
through that instance without any trace in the source). Large kernel computations
(`decide +kernel`) hold their memory until the declaration ends: cut them into several
theorems, keep those files free of Mathlib imports, and set `Elab.async false` in them.
The kernel is slow per operation (about 25 µs on integers, 5 to 10 µs on natural numbers) and
a recursion with a large natural number as fuel is quadratic: design kernel checks around
few operations and natural numbers, and give each case a certificate instead of letting the
kernel search. More from entry 43, all measured: a formula nested `d` deep costs like `d²`,
and so does an argument that is accumulated without being evaluated (keep formulas shallow);
a recursion costs about 50 µs a step; one `decide` over a long list is superlinear in its
length (cut tables into theorems of about 100 entries); write arithmetic on large constants
with `Nat.mul`, `Nat.mod`, `Nat.shiftRight`, `Nat.land` directly, not with `*`, `%`, `/`;
a linear form can be one multiplication of two packed numbers
(`Fermat/TwentyNine/Fourteen/PrimeCheck.lean`, `mid`). Prototype and time on a few hundred
cases before generating a table. A count of many objects can be one power of one large
number, read off digit by digit (`Fermat/Lattice/Pigeonhole.lean`, `theta`, `countLB`).

Instance search has three times brought foreign theory under a proof without any trace in
the source: `NormMulClass.toNoZeroDivisors` (twice) and
`IsRegularLocalRing.instOfIsLocalRingOfIsDomainOfIsPrincipalIdealRing` (entry 45: facts
about a field found through regular local rings and Dedekind domains). Only the audit
shows it; switch the instance off at the top of the file.
