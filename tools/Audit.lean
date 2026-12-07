import Lean

/-!
# `tools/Audit.lean`: what did the kernel actually check?

The project says of some proofs that they use "whole numbers only".  Prose cannot settle that:
a tactic or an instance path can pull in the real numbers behind a statement about `ℤ` without
any trace in the source.  (It happened: under `import Mathlib`, `NoZeroDivisors ℤ` was found
through `NormMulClass.toNoZeroDivisors`, that is, through the norm on `ℤ` with values in `ℝ`.)
This script reads the compiled proof terms instead.

For each theorem named, it walks every constant the proof term depends on, transitively (the
same walk as `#print axioms`: type and value of every definition and theorem, type and
constructors of every inductive type), looks up the module each constant is defined in, and
reports

* (a) the axioms;
* (b) the modules, grouped into areas (`rules` and `componentRules` below), with the number of
  constants in each;
* (c) for each area that is not plain whole-number material, where it enters: the constants
  of the area that are referred to from outside it, who refers to them (project constants
  first), and one shortest chain from the theorem down to the area;
* a summary: per theorem, and as two tables theorem × area.

## Usage

From the project root, with the project built (the script only reads `.olean` files, it
compiles nothing; about half a minute for the default list):

```
lake env lean --run tools/Audit.lean                      # the headline theorems, full report
lake env lean --run tools/Audit.lean --table              # only the summary and the tables
lake env lean --run tools/Audit.lean --strict --table     # exit code 3 if anything is foreign
lake env lean --run tools/Audit.lean Fermat.caseI Fermat.Seven.fermatLastTheoremSeven
lake env lean --run tools/Audit.lean --import Fermat.Germain Fermat.caseI
lake env lean --run tools/Audit.lean --modules Fermat.caseI      # also list every module
lake env lean --run tools/Audit.lean --edges 40 Fermat.caseI     # more entry targets per area
lake env lean --run tools/Audit.lean --why Rat Fermat.caseI      # shortest chain to a constant
```

Names are full constant names; any constant can be audited, including Mathlib's (for example
`--import Mathlib.NumberTheory.FLT.Basic FermatLastTheoremFor fermatLastTheoremFor_iff_int`).
`--import M` (repeatable) replaces the default list of modules to load.  Exit code: 0; 1 if a
name was not found; 2 for a bad option; with `--strict`, 3 if some audited constant reaches a
foreign area or an axiom other than `propext`, `Classical.choice`, `Quot.sound`.

After editing a file, its `.olean` must be rebuilt before the audit sees the change.

## What "whole numbers only" means here

Every module belongs to one area, every area to one of three tiers.

* **foreign** (tier `F`): modules about the real or complex numbers (Cauchy sequences
  included), analysis, topology, filters, measure theory, geometry, p-adic numbers, number
  fields, cyclotomic rings, quadratic rings (`ℤ[√d]`, `QuadraticAlgebra`, Gaussian integers),
  field extensions and Galois theory, power series.
  **A proof is "whole numbers only" if its closure contains no constant of tier `F`.**
* **reported** (tier `R`): not whole numbers themselves, but finite or formal bookkeeping over
  them; listed so that the reader can judge.  `Rat` (ℚ), `ZMod` (remainders modulo `q`;
  acceptable), `FiniteField`, `Polynomial`, `RootsOfUnity` (primitive roots modulo `q`),
  `Field (structure)` (the definitions of `DivisionRing`, `Field` and lemmas about fields in
  general), `Ideal/Module` (ideals, submodules, principal ideal rings), `GroupTheory`
  (subgroups, cosets, cyclic groups, order of an element), `Cardinal/Zorn`, and anything in
  Mathlib that nobody has classified (`Mathlib (other)`).
* **base** (tier `B`): Lean core, `Nat`, `Int`, lists, finite sets, logic, order, the general
  algebraic hierarchy (monoids, rings, ordered rings as structures), divisibility and unique
  factorisation, elementary number theory files, the support lemmas of tactics.

Cautions when reading the output.

1. The closure follows *types* as well as proofs.  Mathlib's `DivisionRing` and `Field`
   structures have fields `ratCast`, `qsmul`, `nnratCast`, so anything that mentions a field
   (`ZMod q` for a prime `q`, say) reaches the *type* `ℚ` without using a single fact about
   it.  Part (c) tells the two situations apart: if the only constants referring to `Rat` are
   `Field.mk`, `DivisionRing.mk`, `ZMod.instField` and the like, no rational arithmetic was
   used.
2. A tier `R` or `F` area can be present only because of the path instance search happened to
   take.  Part (c) names the instance, which is usually enough to see it.
3. The walk is over the constants the kernel checked.  It says nothing about which tactics
   ran, only about what they produced.
4. Like `#print axioms`, the walk follows `const` nodes.  A structure named only by a
   projection node is still reached, through the type of the term projected from.
-/

open Lean

namespace Audit

/-- Tier of an area: foreign, reported, base, or the project itself. -/
inductive Tier | F | R | B | P
  deriving BEq, Repr, Inhabited

def Tier.tag : Tier → String
  | .F => "F" | .R => "R" | .B => "B" | .P => "P"

/-- Module prefix → (area, tier).  First match wins, so longer prefixes come first.
The list was written against the modules the project actually reaches (`--modules` prints
them); a Mathlib module nobody has classified lands in `Mathlib (other)`, tier `R`, so a new
dependency is reported, never silently accepted. -/
def rules : List (String × String × Tier) := [
  ("Fermat", "project", .P),
  -- foreign: other number systems, limits, infinite processes
  ("Mathlib.Basic.Real", "Real", .F),
  ("Mathlib.Basic.NNReal", "Real", .F),
  ("Mathlib.Basic.ENNReal", "Real", .F),
  ("Mathlib.Basic.Complex", "Complex", .F),
  ("Mathlib.Data.Real", "Real", .F),
  ("Mathlib.Data.NNReal", "Real", .F),
  ("Mathlib.Data.ENNReal", "Real", .F),
  ("Mathlib.Data.EReal", "Real", .F),
  ("Mathlib.Data.Complex", "Complex", .F),
  ("Mathlib.Algebra.Order.CauSeq", "Real", .F),
  ("Mathlib.Algebra.Order.CompleteField", "Real", .F),
  ("Mathlib.NumberTheory.Real", "Real", .F),
  ("Mathlib.Analysis", "Analysis", .F),
  ("Mathlib.Data.Analysis", "Analysis", .F),
  ("Mathlib.Topology", "Topology", .F),
  ("Mathlib.AlgebraicTopology", "Topology", .F),
  ("Mathlib.Order.Filter", "Filter", .F),
  ("Mathlib.MeasureTheory", "MeasureTheory", .F),
  ("Mathlib.Probability", "MeasureTheory", .F),
  ("Mathlib.InformationTheory", "MeasureTheory", .F),
  ("Mathlib.Geometry", "Geometry", .F),
  ("Mathlib.AlgebraicGeometry", "Geometry", .F),
  ("Mathlib.NumberTheory.Padics", "Padics", .F),
  ("Mathlib.RingTheory.WittVector", "Padics", .F),
  ("Mathlib.NumberTheory.NumberField", "NumberField", .F),
  ("Mathlib.NumberTheory.ClassNumber", "NumberField", .F),
  ("Mathlib.NumberTheory.RamificationInertia", "NumberField", .F),
  ("Mathlib.NumberTheory.KummerDedekind", "NumberField", .F),
  ("Mathlib.NumberTheory.LocalField", "NumberField", .F),
  ("Mathlib.NumberTheory.FunctionField", "NumberField", .F),
  ("Mathlib.RingTheory.DedekindDomain", "NumberField", .F),
  ("Mathlib.RingTheory.ClassGroup", "NumberField", .F),
  ("Mathlib.RingTheory.FractionalIdeal", "NumberField", .F),
  ("Mathlib.RingTheory.Valuation", "NumberField", .F),
  ("Mathlib.RingTheory.IntegralClosure", "NumberField", .F),
  ("Mathlib.RingTheory.Discriminant", "NumberField", .F),
  ("Mathlib.RingTheory.Norm", "NumberField", .F),
  ("Mathlib.RingTheory.Trace", "NumberField", .F),
  ("Mathlib.NumberTheory.Cyclotomic", "Cyclotomic", .F),
  ("Mathlib.RingTheory.Polynomial.Cyclotomic", "Cyclotomic", .F),
  ("Mathlib.NumberTheory.FLT.Three", "Cyclotomic", .F),
  ("Mathlib.NumberTheory.Zsqrtd", "Zsqrtd", .F),
  ("Mathlib.NumberTheory.Pell", "Zsqrtd", .F),
  ("Mathlib.Algebra.QuadraticAlgebra", "QuadraticAlgebra", .F),
  ("Mathlib.RingTheory.QuadraticAlgebra", "QuadraticAlgebra", .F),
  ("Mathlib.FieldTheory.Finite", "FiniteField", .R),
  ("Mathlib.FieldTheory", "FieldTheory", .F),
  ("Mathlib.RingTheory.Algebraic", "FieldTheory", .F),
  ("Mathlib.RingTheory.AdjoinRoot", "FieldTheory", .F),
  ("Mathlib.RingTheory.Adjoin", "FieldTheory", .F),
  ("Mathlib.RingTheory.PowerSeries", "PowerSeries", .F),
  ("Mathlib.RingTheory.MvPowerSeries", "PowerSeries", .F),
  ("Mathlib.RingTheory.HahnSeries", "PowerSeries", .F),
  ("Mathlib.NumberTheory.LSeries", "Analysis", .F),
  ("Mathlib.NumberTheory.ModularForms", "Analysis", .F),
  ("Mathlib.NumberTheory.EulerProduct", "Analysis", .F),
  ("Mathlib.NumberTheory.Harmonic", "Analysis", .F),
  ("Mathlib.NumberTheory.Transcendental", "Analysis", .F),
  ("Mathlib.NumberTheory.DiophantineApproximation", "Analysis", .F),
  -- reported: finite or formal bookkeeping over the whole numbers
  ("Init.Data.Rat", "Rat", .R),
  ("Batteries.Data.Rat", "Rat", .R),
  ("Mathlib.Data.Rat", "Rat", .R),
  ("Mathlib.Data.NNRat", "Rat", .R),
  ("Mathlib.Algebra.Order.Nonneg", "Rat", .R),
  ("Mathlib.Algebra.Field", "Field (structure)", .R),
  ("Mathlib.Algebra.Order.Field", "Field (structure)", .R),
  ("Mathlib.Tactic.FieldSimp", "Field (structure)", .R),
  ("Mathlib.Data.ZMod", "ZMod", .R),
  ("Mathlib.RingTheory.ZMod", "ZMod", .R),
  ("Mathlib.Algebra.CharP", "ZMod", .R),
  ("Mathlib.NumberTheory.LegendreSymbol", "ZMod", .R),
  ("Mathlib.NumberTheory.Wilson", "ZMod", .R),
  ("Mathlib.NumberTheory.Fermat", "ZMod", .R),
  ("Mathlib.Algebra.Polynomial", "Polynomial", .R),
  ("Mathlib.RingTheory.Polynomial", "Polynomial", .R),
  ("Mathlib.Algebra.MvPolynomial", "Polynomial", .R),
  ("Mathlib.RingTheory.MvPolynomial", "Polynomial", .R),
  ("Mathlib.Algebra.MonoidAlgebra", "Polynomial", .R),
  ("Mathlib.RingTheory.RootsOfUnity", "RootsOfUnity", .R),
  ("Mathlib.RingTheory.IntegralDomain", "RootsOfUnity", .R),
  ("Mathlib.RingTheory.Coprime", "Mathlib.RingTheory (divisibility)", .B),
  ("Mathlib.RingTheory.Int", "Mathlib.RingTheory (divisibility)", .B),
  ("Mathlib.RingTheory.Multiplicity", "Mathlib.RingTheory (divisibility)", .B),
  ("Mathlib.RingTheory.UniqueFactorizationDomain", "Mathlib.RingTheory (divisibility)", .B),
  ("Mathlib.RingTheory.Nilpotent", "Mathlib.RingTheory (divisibility)", .B),
  ("Mathlib.RingTheory.EuclideanDomain", "Mathlib.RingTheory (divisibility)", .B),
  ("Mathlib.RingTheory", "Ideal/Module", .R),
  ("Mathlib.LinearAlgebra", "Ideal/Module", .R),
  ("Mathlib.Algebra.Module", "Ideal/Module", .R),
  ("Mathlib.Algebra.Algebra", "Ideal/Module", .R),
  ("Mathlib.GroupTheory.GroupAction", "Mathlib.Algebra", .B),
  ("Mathlib.GroupTheory.Congruence", "Mathlib.Algebra", .B),
  ("Mathlib.GroupTheory.Submonoid", "Mathlib.Algebra", .B),
  ("Mathlib.GroupTheory", "GroupTheory", .R),
  ("Mathlib.Dynamics", "GroupTheory", .R),
  ("Mathlib.Algebra.Category", "CategoryTheory", .R),
  ("Mathlib.CategoryTheory", "CategoryTheory", .R),
  ("Mathlib.SetTheory", "Cardinal/Zorn", .R),
  ("Mathlib.Data.ENat", "Cardinal/Zorn", .R),
  ("Mathlib.Order.Zorn", "Cardinal/Zorn", .R),
  ("Mathlib.Order.BourbakiWitt", "Cardinal/Zorn", .R),
  ("Mathlib.Algebra.Order.Archimedean", "Archimedean/floor", .R),
  ("Mathlib.Algebra.Order.Floor", "Archimedean/floor", .R),
  ("Mathlib.NumberTheory.FLT.Four", "Mathlib.NumberTheory (elementary)", .B),
  ("Mathlib.NumberTheory.FLT.Basic", "Mathlib.NumberTheory (elementary)", .B),
  ("Mathlib.NumberTheory.FLT.MasonStothers", "Polynomial", .R),
  ("Mathlib.NumberTheory.FLT.Polynomial", "Polynomial", .R),
  ("Mathlib.NumberTheory.PythagoreanTriples", "Mathlib.NumberTheory (elementary)", .B),
  ("Mathlib.NumberTheory.Divisors", "Mathlib.NumberTheory (elementary)", .B),
  ("Mathlib.NumberTheory.Basic", "Mathlib.NumberTheory (elementary)", .B),
  ("Mathlib.NumberTheory.Multiplicity", "Mathlib.NumberTheory (elementary)", .B),
  ("Mathlib.NumberTheory", "NumberTheory (other)", .R),
  -- base
  ("Mathlib.Tactic", "Mathlib.Tactic", .B),
  ("Mathlib.Util", "Mathlib.Tactic", .B),
  ("Mathlib.Lean", "Mathlib.Tactic", .B),
  ("Mathlib.Algebra", "Mathlib.Algebra", .B),
  ("Mathlib.Combinatorics.Pigeonhole", "Mathlib.Data (finite sets etc.)", .B),
  ("Mathlib.Data.Int", "Mathlib.Data.Int", .B),
  ("Mathlib.Data.Nat", "Mathlib.Data.Nat", .B),
  ("Mathlib.Data", "Mathlib.Data (finite sets etc.)", .B),
  ("Mathlib.Order", "Mathlib.Order", .B),
  ("Mathlib.Logic", "Mathlib.Logic", .B),
  ("Mathlib.Basic", "Mathlib.Logic", .B),
  ("Mathlib.Control", "Mathlib.Logic", .B),
  ("Mathlib.Init", "Mathlib.Logic", .B),
  ("Mathlib", "Mathlib (other)", .R),
  ("Init", "Lean core", .B),
  ("Std", "Lean core", .B),
  ("Lean", "Lean core", .B),
  ("Batteries", "Batteries", .B),
  ("Aesop", "Batteries", .B),
  ("Qq", "Batteries", .B),
  ("Plausible", "Batteries", .B),
  ("ProofWidgets", "Batteries", .B),
  ("ImportGraph", "Batteries", .B),
  ("LeanSearchClient", "Batteries", .B)]

/-- A module is also classified by a telling path component, wherever it sits in Mathlib
(for instance `Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Algebra.Ring.Rat`).
These are tried before `rules`. -/
def componentRules : List (String × String × Tier) := [
  ("Real", "Real", .F), ("NNReal", "Real", .F), ("ENNReal", "Real", .F), ("EReal", "Real", .F),
  ("Complex", "Complex", .F), ("Padics", "Padics", .F), ("Cyclotomic", "Cyclotomic", .F),
  ("Zsqrtd", "Zsqrtd", .F), ("GaussianInt", "Zsqrtd", .F), ("NumberField", "NumberField", .F),
  ("Rat", "Rat", .R), ("NNRat", "Rat", .R), ("ZMod", "ZMod", .R),
  ("Polynomial", "Polynomial", .R), ("MvPolynomial", "Polynomial", .R)]

/-- `p` is `m` or a dot-prefix of it. -/
def isModPrefix (p m : String) : Bool :=
  m == p || (p ++ ".").isPrefixOf m

def classify (m : String) : String × Tier :=
  let comps := m.splitOn "."
  if comps.head? == some "Fermat" then ("project", .P) else
  match componentRules.find? (fun r => comps.contains r.1) with
  | some (_, a, t) => (a, t)
  | none =>
    match rules.find? (fun r => isModPrefix r.1 m) with
    | some (_, a, t) => (a, t)
    | none => ("unclassified", .R)

/-- Direct dependencies of a constant, as `#print axioms` follows them: the type and the
value of a definition or theorem; the type of an axiom, constructor or recursor; the type and
the constructors of an inductive type. -/
def directDeps (ci : ConstantInfo) : Array Name :=
  let raw := match ci with
    | .axiomInfo v => v.type.getUsedConstants
    | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
    | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
    | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
    | .quotInfo _ => #[]
    | .ctorInfo v => v.type.getUsedConstants
    | .recInfo v => v.type.getUsedConstants
    | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
  -- remove duplicates, keep order
  (raw.foldl (init := ((#[] : Array Name), ({} : Std.HashSet Name))) fun (out, seen) n =>
    if seen.contains n then (out, seen) else (out.push n, seen.insert n)).1

/-- Type constants whose presence is reported by name, whatever module they live in. -/
def markers : List Name := [
  `Real, `NNReal, `ENNReal, `Complex, `Rat, `NNRat, `ZMod, `Polynomial, `MvPolynomial,
  `Zsqrtd, `QuadraticAlgebra, `GaussianInt, `Filter, `TopologicalSpace, `MetricSpace,
  `NormedRing, `NormedField, `MeasureTheory.Measure, `NumberField, `IsCyclotomicExtension,
  `CyclotomicField, `IsPrimitiveRoot, `Ideal, `Submodule, `Module, `Subgroup, `Field,
  `DivisionRing, `Cardinal, `Ordinal, `PadicInt, `Padic, `IntermediateField, `AlgebraicClosure,
  `PowerSeries, `CauSeq]

/-- Everything the run remembers between theorems. -/
structure Ctx where
  env : Environment
  /-- memoised `directDeps` -/
  deps : Std.HashMap Name (Array Name) := {}
  /-- memoised (module, area, tier) of a constant -/
  info : Std.HashMap Name (String × String × Tier) := {}

abbrev M := StateT Ctx IO

def depsOf (c : Name) : M (Array Name) := do
  if let some d := (← get).deps[c]? then return d
  let d := match (← get).env.find? c with
    | some ci => directDeps ci
    | none => #[]
  modify fun s => { s with deps := s.deps.insert c d }
  return d

def infoOf (c : Name) : M (String × String × Tier) := do
  if let some i := (← get).info[c]? then return i
  let env := (← get).env
  let m := match env.getModuleIdxFor? c with
    | some idx => toString (env.header.moduleNames[idx.toNat]!)
    | none => "?"
  let (a, t) := classify m
  modify fun s => { s with info := s.info.insert c (m, a, t) }
  return (m, a, t)

structure Closure where
  /-- constants reached, in breadth-first order -/
  order : Array Name := #[]
  /-- breadth-first parent of each reached constant (the root is its own parent) -/
  parent : Std.HashMap Name Name := {}

/-- Breadth-first closure of `root` under `directDeps`. -/
def closure (root : Name) : M Closure := do
  let mut order : Array Name := #[root]
  let mut parent : Std.HashMap Name Name := ({} : Std.HashMap Name Name).insert root root
  let mut i := 0
  while i < order.size do
    let c := order[i]!
    i := i + 1
    for d in ← depsOf c do
      unless parent.contains d do
        parent := parent.insert d c
        order := order.push d
  return { order, parent }

/-- The breadth-first (hence shortest) chain from the root down to `c`. -/
def chainTo (cl : Closure) (c : Name) : List Name := Id.run do
  let mut out := [c]
  let mut cur := c
  let mut fuel := cl.order.size + 1
  while fuel > 0 do
    fuel := fuel - 1
    match cl.parent[cur]? with
    | some p => if p == cur then break else out := p :: out; cur := p
    | none => break
  return out

structure Opts where
  imports : Array Name := #[]
  names : Array Name := #[]
  tableOnly : Bool := false
  strict : Bool := false
  listModules : Bool := false
  maxEdges : Nat := 8
  why : Array Name := #[]

def defaultImports : Array Name := #[
  `Fermat.Three.Descent, `Fermat.Other.FourMinus, `Fermat.Other.CubeTwo, `Fermat.Five.Descent,
  `Fermat.Seven.Quartic, `Fermat.Frontier, `Fermat.Germain, `Fermat.CaseI.Below100000,
  `Fermat.GermainPlan.Basic, `Fermat.GermainPlan.Finite, `Fermat.GermainPlan.Complete,
  `Fermat.Eleven.Frontier]

def defaultNames : Array Name := #[
  `Fermat.Three.fermatLastTheoremThree',
  `Fermat.Other.fermatLastTheoremFor_four,
  `Fermat.Other.not_fourMinus,
  `Fermat.Other.eq_of_cube_add_cube_eq_two_cube,
  `Fermat.Five.fermatLastTheoremFive,
  `Fermat.Seven.fermatLastTheoremSeven,
  `Fermat.fermatLastTheoremFor_le_ten,
  `Fermat.caseI,
  `Fermat.caseI_nat_lt_100000,
  `Fermat.dvd_of_restrictive,
  `Fermat.finite_restrictive,
  `Fermat.restrictive_seven_iff,
  `Fermat.fermatLastTheorem_of_gap_100000,
  `Fermat.Zeta11.Z11.div_rem,
  `Fermat.Zeta11.R5.real_unit_eq,
  `Fermat.Zeta11.Z11.unit_form,
  `Fermat.Zeta11.Z11.kummer,
  `Fermat.Zeta11.fermatLastTheoremEleven',
  `Fermat.fermatLastTheoremFor_le_twelve]

partial def parseArgs (o : Opts) : List String → Except String Opts
  | [] => pure o
  | "--table" :: r => parseArgs { o with tableOnly := true } r
  | "--strict" :: r => parseArgs { o with strict := true } r
  | "--modules" :: r => parseArgs { o with listModules := true } r
  | "--import" :: m :: r => parseArgs { o with imports := o.imports.push m.toName } r
  | "--edges" :: n :: r => parseArgs { o with maxEdges := n.toNat! } r
  | "--why" :: c :: r => parseArgs { o with why := o.why.push c.toName } r
  | a :: r =>
    if a.startsWith "--" then throw s!"unknown option {a}"
    else parseArgs { o with names := o.names.push a.toName } r

def fmtChain (ch : List Name) : M String := do
  let lines ← ch.mapM fun c => do
    let (m, a, t) ← infoOf c
    pure s!"          {c}   [{m}; {t.tag} {a}]"
  return String.intercalate "\n" lines

/-- Dependency edges `x → y` crossing into some set of constants, grouped by target `y`. -/
structure Entries where
  /-- target ↦ sources, in breadth-first order of the sources -/
  byTarget : Std.HashMap Name (Array Name) := {}
  targets : Array Name := #[]
  edges : Nat := 0

def Entries.add (e : Entries) (x y : Name) : Entries :=
  { byTarget := e.byTarget.insert y ((e.byTarget.getD y #[]).push x)
    targets := if e.byTarget.contains y then e.targets else e.targets.push y
    edges := e.edges + 1 }

/-- Print the entries: for each target, how many constants refer to it and the first few,
project constants first. -/
def Entries.print (e : Entries) (max : Nat) : M Unit := do
  let mut k := 0
  -- targets referred to from the project first
  let mut scored : Array (Nat × Name) := #[]
  for y in e.targets do
    let srcs := e.byTarget.getD y #[]
    let mut np := 0
    for x in srcs do
      if (← infoOf x).2.2 == .P then np := np + 1
    scored := scored.push (np, y)
  let size := fun (y : Name) => (e.byTarget.getD y #[]).size
  let sorted := scored.qsort (fun a b => a.1 > b.1 || (a.1 == b.1 && size a.2 > size b.2))
  for (np, y) in sorted do
    if k < max then
      let srcs := e.byTarget.getD y #[]
      let mut proj : Array Name := #[]
      let mut other : Array Name := #[]
      for x in srcs do
        if (← infoOf x).2.2 == .P then proj := proj.push x else other := other.push x
      let shown := (proj ++ other).extract 0 4
      let more := if srcs.size > 4 then s!", … ({srcs.size} in all, {np} in the project)" else ""
      IO.println s!"          {y}  ←  {String.intercalate ", " (shown.toList.map toString)}{more}"
    k := k + 1
  if k > max then IO.println s!"          … and {k - max} more targets"

/-- Result for one theorem: per area (tier, #constants, #modules). -/
structure Row where
  name : Name
  size : Nat
  axioms : Array Name
  areas : Array (String × Tier × Nat × Nat)
  markers : Array Name

def tierRank : Tier → Nat
  | .F => 0 | .R => 1 | .B => 2 | .P => 3

def auditOne (o : Opts) (root : Name) : M Row := do
  let env := (← get).env
  let cl ← closure root
  -- group by area
  let mut count : Std.HashMap String (Tier × Nat) := {}
  let mut modsOf : Std.HashMap String (Std.HashSet String) := {}
  let mut first : Std.HashMap String Name := {}
  let mut firstF : Option Name := none
  let mut axioms : Array Name := #[]
  -- crossing edges: into each area, and into tier F as a whole
  let mut entries : Std.HashMap String Entries := {}
  let mut entriesF : Entries := {}
  for c in cl.order do
    let (m, a, t) ← infoOf c
    count := count.insert a (t, (count.getD a (t, 0)).2 + 1)
    modsOf := modsOf.insert a ((modsOf.getD a {}).insert m)
    unless first.contains a do first := first.insert a c
    if t == .F && firstF.isNone then firstF := some c
    if let some (.axiomInfo _) := env.find? c then axioms := axioms.push c
    for d in ← depsOf c do
      let (_, a', t') ← infoOf d
      if a' != a && (t' == .F || t' == .R) then
        entries := entries.insert a' ((entries.getD a' {}).add c d)
      if t' == .F && t != .F then entriesF := entriesF.add c d
  axioms := axioms.qsort (fun a b => a.toString < b.toString)
  let areas := count.toArray.map (fun (a, t, n) => (a, t, n, (modsOf.getD a {}).size))
  let areas := areas.qsort (fun x y =>
    tierRank x.2.1 < tierRank y.2.1 || (tierRank x.2.1 == tierRank y.2.1 && x.1 < y.1))
  let marks := (markers.filter cl.parent.contains).toArray
  unless o.tableOnly do
    IO.println s!"\n=== {root}   [{(← infoOf root).1}]"
    IO.println s!"  constants in closure: {cl.order.size}"
    IO.println s!"  (a) axioms: {axioms.toList}"
    IO.println s!"  marker types reached: {marks.toList}"
    IO.println "  (b) areas (tier, constants, modules):"
    for (a, t, n, k) in areas do
      IO.println s!"      [{t.tag}] {a}: {n} constants in {k} modules"
    if o.listModules then
      IO.println "  modules:"
      for (a, _, _, _) in areas do
        let ms := (modsOf.getD a {}).toArray.qsort (· < ·)
        IO.println s!"      {a}:"
        for m in ms do IO.println s!"          {m}"
    IO.println "  (c) where the foreign [F] and reported [R] areas enter"
    IO.println "      (target ← constants that refer to it directly; project constants first)"
    match firstF with
    | none => IO.println "    [F] as a whole: nothing foreign in the closure"
    | some y =>
      IO.println s!"    [F] as a whole: {entriesF.edges} edges from non-foreign constants \
        into {entriesF.targets.size} foreign constants"
      entriesF.print o.maxEdges
      -- the project constants that refer to a foreign constant directly, by module
      let mut srcMods : Array String := #[]
      let mut srcs : Std.HashMap String (Array String) := {}
      for c in cl.order do
        let (m, _, t) ← infoOf c
        if t == .P then
          let mut hit : Array String := #[]
          for d in ← depsOf c do
            let (_, a', t') ← infoOf d
            if t' == .F && !hit.contains a' then hit := hit.push a'
          unless hit.isEmpty do
            unless srcs.contains m do srcMods := srcMods.push m
            srcs := srcs.insert m ((srcs.getD m #[]).push
              s!"{c} ({String.intercalate ", " hit.toList})")
      IO.println "        project constants that refer to a foreign constant directly:"
      if srcMods.isEmpty then IO.println "          none (it enters below the project, see chain)"
      for m in srcMods do
        IO.println s!"          {m}: {String.intercalate ", " (srcs.getD m #[]).toList}"
      IO.println "        shortest chain:"
      IO.println (← fmtChain (chainTo cl y))
    for (a, t, _, _) in areas do
      if t == .F || t == .R then
        let e := entries.getD a {}
        IO.println s!"    [{t.tag}] {a}: {e.edges} edges into {e.targets.size} of its constants"
        e.print o.maxEdges
        if let some y := first[a]? then
          IO.println "        shortest chain:"
          IO.println (← fmtChain (chainTo cl y))
    for w in o.why do
      if cl.parent.contains w then
        IO.println s!"  --why {w}:"
        IO.println (← fmtChain (chainTo cl w))
      else
        IO.println s!"  --why {w}: not in the closure"
  return { name := root, size := cl.order.size, axioms, areas, markers := marks }

def printTable (rows : Array Row) : IO Unit := do
  IO.println "\n=== Summary"
  IO.println "Tier F = foreign (reals, analysis, topology, filters, number fields, cyclotomic and \
    quadratic rings, field theory).\nTier R = reported (ℚ, ZMod, finite fields, polynomials, \
    ideals/modules, group theory, cardinals).\nNumbers are counts of constants in the closure."
  let std := [`propext, `Classical.choice, `Quot.sound]
  for r in rows do
    let f := r.areas.filter (·.2.1 == .F) |>.map (fun (a, _, n, _) => s!"{a} {n}")
    let rr := r.areas.filter (·.2.1 == .R) |>.map (fun (a, _, n, _) => s!"{a} {n}")
    let extra := r.axioms.filter (!std.contains ·)
    IO.println s!"\n{r.name}   ({r.size} constants)"
    IO.println s!"    axioms:   {r.axioms.toList}{if extra.isEmpty then "" else "  NON-STANDARD"}"
    IO.println s!"    foreign:  {if f.isEmpty then "none  (whole numbers only)" else
      String.intercalate ", " f.toList}"
    IO.println s!"    reported: {if rr.isEmpty then "none" else String.intercalate ", " rr.toList}"
    IO.println s!"    marker types: {r.markers.toList}"
  -- matrix: theorem × area, one table per tier
  for tier in [Tier.F, Tier.R] do
    let mut cols : Array String := #[]
    for r in rows do
      for (a, t, _, _) in r.areas do
        if t == tier && !cols.contains a then cols := cols.push a
    cols := cols.qsort (· < ·)
    IO.println s!"\nTier {tier.tag}, theorem × area:\n"
    if cols.isEmpty then
      IO.println "(no theorem reaches any area of this tier)"
    else
      IO.println s!"| theorem | {String.intercalate " | " cols.toList} |"
      IO.println s!"|---|{String.join (cols.toList.map fun _ => "---|")}"
      for r in rows do
        let cells := cols.toList.map fun c =>
          match r.areas.find? (·.1 == c) with
          | some (_, _, n, _) => toString n
          | none => "–"
        IO.println s!"| `{r.name}` | {String.intercalate " | " cells} |"

end Audit

open Audit in
unsafe def main (args : List String) : IO UInt32 := do
  let o ← match parseArgs {} args with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  let o := { o with
    imports := if o.imports.isEmpty then defaultImports else o.imports
    names := if o.names.isEmpty then defaultNames else o.names }
  initSearchPath (← findSysroot)
  let env ← importModules (o.imports.map fun m => { module := m }) {} (loadExts := false)
  let run : M (Array Row × Bool) := do
    let mut rows := #[]
    let mut missing := false
    for n in o.names do
      if env.contains n then
        rows := rows.push (← auditOne o n)
      else
        IO.eprintln s!"not found: {n}"
        missing := true
    return (rows, missing)
  let ((rows, missing), _) ← run.run { env }
  printTable rows
  let std := [`propext, `Classical.choice, `Quot.sound]
  let bad := rows.filter fun r =>
    r.areas.any (·.2.1 == .F) || r.axioms.any (!std.contains ·)
  if missing then return 1
  if o.strict && !bad.isEmpty then
    IO.eprintln s!"--strict: foreign areas or non-standard axioms in \
      {bad.toList.map (·.name)}"
    return 3
  return 0
