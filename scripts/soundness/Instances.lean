import GameTheoryLib
import GameTheoryLib.Examples
import GameTheoryLib.Papers

/-!
# Search for two different structures on one type

A statement such as `[NormedAddCommGroup E] [TopologicalSpace E]` has two unrelated topologies on `E`,
and continuity means one of them without saying so. For each declaration, this script compares the
instances that its arguments give on the same type. Every mismatch is a finding.

`node check.mjs` runs it. It first checks that it finds the mismatch planted below.
-/

open Lean Meta

namespace Planted

theorem two_topologies {E : Type} [NormedAddCommGroup E] [TopologicalSpace E] (_ : E) : True :=
  trivial

theorem one_topology {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] (_ : E) : True := trivial

end Planted

/-- The classes to compare. Each one is data, so two instances can differ. -/
private def probes : List Name := [``TopologicalSpace, ``MeasurableSpace, ``LE, ``LT, ``Add, ``Zero,
  ``One, ``Mul, ``Neg, ``PseudoMetricSpace, ``UniformSpace, ``Norm, ``Max, ``Min]

/-- The classes for which two arguments of a statement give different instances on one type. -/
private def mismatches (t : Expr) : MetaM (List Name) :=
  forallTelescope t fun xs _ => do
    let mut found : Array (Name × Expr × Expr) := #[]
    let mut out := []
    for x in xs do
      let d ← x.fvarId!.getDecl
      unless d.binderInfo.isInstImplicit do continue
      let new ← forallTelescope d.type fun ys c => do
        let some cls := c.getAppFn.constName? | return #[]
        let mut res := #[]
        for a in c.getAppArgs do
          unless (← inferType a).isSort do continue
          for p in probes do
            let goal ← try mkAppM p #[a] catch _ => continue
            -- Only this argument is available.
            let r ← withLCtx (← getLCtx) #[{ className := cls, fvar := x }] <| withReducible do
              try synthInstance? goal catch _ => pure none
            if let some e := r then
              if e.containsFVar x.fvarId! then
                res := res.push (p, ← mkLambdaFVars ys a, ← mkLambdaFVars ys e)
        return res
      for (p, a, e) in new do
        for (p', a', e') in found do
          if p == p' && a == a' then
            unless ← withTransparency .instances <| isDefEq e e' do out := p :: out
        found := found.push (p, a, e)
    return out.eraseDups

run_meta do
  let env ← getEnv
  let check (n : Name) : MetaM (List Name) := do
    let some info := env.find? n | return []
    withCurrHeartbeats <| mismatches info.type
  if (← check ``Planted.two_topologies).isEmpty then
    throwError "The search is broken: it misses two topologies on one type"
  unless (← check ``Planted.one_topology).isEmpty do
    throwError "The search is broken: it reports a statement with one topology"
  let mut checked : Nat := 0
  let mut bad : Array MessageData := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`GameTheoryLib).isPrefixOf mod do continue
    for n in data.constNames do
      if n.isInternalDetail then continue
      let some info := env.find? n | continue
      unless info.isTheorem || info.isDefinition || info.isInductive do continue
      checked := checked + 1
      let r ← check n
      unless r.isEmpty do bad := bad.push m!"{n}: {r}"
  unless bad.isEmpty do
    throwError "Two different instances on one type:\n{MessageData.joinSep bad.toList "\n"}"
  IO.println s!"DONE {checked} declarations, no mismatched instances"
