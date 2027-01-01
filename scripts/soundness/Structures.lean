import tests.CoalitionalConsumer
import tests.Consumer
import tests.DecompositionConsumer
import tests.DynamicConsumer
import tests.Examples.CoalitionalConsumer
import tests.Examples.DynamicConsumer
import tests.Examples.ExtensiveFormConsumer
import tests.Examples.InformationConsumer
import tests.Examples.MeanFieldConsumer
import tests.Examples.NormalFormConsumer
import tests.Examples.PopulationConsumer
import tests.Examples.RepeatedConsumer
import tests.ExamplesConsumer
import tests.ExtensiveFormConsumer
import tests.FictitiousPlayImports
import tests.InformationConsumer
import tests.MathlibExtrasConsumer
import tests.MeanFieldConsumer
import tests.NormalFormConsumer
import tests.PapersConsumer
import tests.PopulationConsumer
import tests.PotentialConsumer
import tests.RepeatedConsumer
import tests.StructureExamples
import tests.ZeroSumConsumer

/-!
# Structures without an example

A structure can be impossible without anybody noticing: then each theorem about it is empty. For
each structure of the library, this script looks for a declaration in the library, the examples, the
papers or the tests that builds one without any hypothesis. An anonymous `example` does not count, because Lean forgets it, so
give the example a name. The script prints one line for each
structure without such an example, and `scripts/check-examples.mjs` compares them with a list.
-/

open Lean Meta

namespace Planted

structure Impossible : Prop where
  absurd : (1 : ℕ) = 2

theorem impossible_of_impossible (h : Impossible) : Impossible := h

structure Possible : Prop where
  fine : (1 : ℕ) = 1

theorem possible : ∃ n : ℕ, n = 1 ∧ Possible := ⟨1, rfl, ⟨rfl⟩⟩

end Planted

private def isOwn (n : Name) : Bool :=
  (`GameTheoryLib).isPrefixOf n || (`Planted).isPrefixOf n

/-- The structures that a statement builds, also within `∃` and `∧`. -/
private partial def built (env : Environment) (e : Expr) : MetaM NameSet := do
  let e ← whnfR e
  match e.getAppFnArgs with
  | (``And, #[a, b]) => return (← built env a) ++ (← built env b)
  | (``Exists, #[_, p]) => lambdaTelescope p fun _ b => built env b
  | (n, _) => return if isOwn n && isStructure env n then ({} : NameSet).insert n else {}

run_meta do
  let env ← getEnv
  let mut all : Array Name := #[]
  -- For each declaration: the structures it builds, and the structures it needs for that.
  let mut rules : Array (NameSet × NameSet) := #[]
  for (n, info) in env.constants.toList do
    let mod := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    let own := match mod with
      | none => isOwn n
      | some m => (`GameTheoryLib).isPrefixOf m || (`tests).isPrefixOf m
    unless own do continue
    if isStructure env n then
      all := all.push n
      -- An example of a structure is also an example of the structures that it extends.
      for p in getStructureParentInfo env n do
        if isOwn p.structName then rules := rules.push ({p.structName}, {n})
    unless info.isTheorem || info.isDefinition || info.isCtor do continue
    let r? ← forallTelescope info.type fun xs b => do
      let new ← built env b
      if new.isEmpty then return none
      let mut needs : NameSet := {}
      for x in xs do
        let t ← inferType x
        if (← x.fvarId!.getBinderInfo).isInstImplicit then continue
        -- A hypothesis can be impossible, so the declaration is not an example.
        if ← isProp t then return none
        needs := needs ++ (← forallTelescope t fun _ c => built env c)
      return some (new, needs)
    if let some r := r? then rules := rules.push r
  let mut seen : NameSet := {}
  let mut changed := true
  while changed do
    changed := false
    for (new, needs) in rules do
      unless needs.all seen.contains do continue
      for n in new do
        unless seen.contains n do
          seen := seen.insert n
          changed := true
  if seen.contains ``Planted.Impossible then
    throwError "The search is broken: it found an example of an impossible structure"
  unless seen.contains ``Planted.Possible do
    throwError "The search is broken: it misses an example"
  let own := all.filter (`GameTheoryLib).isPrefixOf
  for n in own.qsort Name.lt do
    unless seen.contains n do IO.println s!"NONE {n}"
  IO.println s!"DONE {own.size} structures"
