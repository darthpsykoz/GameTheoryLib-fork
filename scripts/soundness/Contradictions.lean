import GameTheoryLib
import GameTheoryLib.Examples
import GameTheoryLib.Papers

/-!
# Search for contradictory hypotheses

A theorem whose hypotheses contradict each other is true, but it says nothing. For each theorem and
each structure of the library, this script tries to prove `False` from the hypotheses alone. Every
proof is a finding. No finding does not prove that the hypotheses can hold: only an example does.

Run it with `node scripts/soundness.mjs`. The environment variables `SHARD` and `SHARDS` split the
work. The script first checks that it finds the contradictions planted below.
-/

open Lean Meta Elab Tactic Term

namespace Planted

theorem contradictory_order (x : ℝ) (_ : x < 0) (_ : 0 < x) : x = 1 := by grind

structure Impossible (x : ℝ) : Prop where
  neg : x < 0
  large : 1 < x

theorem contradictory_structure (x : ℝ) (h : Impossible x) : x = 2 := by
  have := h.neg.trans (zero_lt_one.trans h.large)
  exact (lt_irrefl _ this).elim

theorem harmless (x : ℝ) (_ : x < 2) (_ : 0 < x) : x = x := rfl

end Planted

/-- Is this a structure of the library, or a planted one? -/
private def isOwn (env : Environment) (n : Name) : Bool :=
  ((`GameTheoryLib).isPrefixOf n || (`Planted).isPrefixOf n) && isStructure env n

/-- Replace hypotheses that are structures of the library by their fields, at most `n` times.
The second part says whether there was any. -/
private partial def splitStructures (g : MVarId) : Nat → MetaM (MVarId × Bool)
  | 0 => return (g, false)
  | n + 1 => g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some h := (← instantiateMVars d.type).getAppFn.constName? | continue
      if isOwn (← getEnv) h && (← isProp d.type) then
        let #[s] ← g.cases d.fvarId | return (g, false)
        return ((← splitStructures s.mvarId n).1, true)
    return (g, false)

/-- Try to derive `False` from the hypotheses of the statement `t`. With `split`, first open the
structures, and give up if there are none. -/
private def refutes (t : Expr) (tac : Syntax) (split : Bool) : TermElabM Bool :=
  withoutModifyingEnv do
    let goal ← forallTelescope t fun xs _ => mkForallFVars xs (mkConst ``False)
    let pf ← mkFreshExprSyntheticOpaqueMVar goal
    let act : TermElabM Bool := withCurrHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 1500 * 1000 }) do
      let (_, g) ← pf.mvarId!.intros
      let (g, any) ← if split then splitStructures g 12 else pure (g, true)
      unless any do return false
      let rest ← Term.withoutErrToSorry <| Tactic.run g (Tactic.withoutRecover (evalTactic tac))
      let pf ← instantiateMVars pf
      return rest.isEmpty && !pf.hasSorry && !pf.hasExprMVar
    let msgs ← Core.getMessageLog
    -- A timeout is not caught by `catch`.
    let r ← tryCatchRuntimeEx act fun _ => return false
    Core.setMessageLog msgs
    return r

/-- The statement whose hypotheses are checked. For a structure, these are its fields. -/
private def statement? (env : Environment) (n : Name) : MetaM (Option Expr) := do
  let some info := env.find? n | return none
  let t ← if isStructure env n then
      let some (.ctorInfo c) := env.find? (getStructureCtor env n).name | return none
      pure c.type
    else if info.isTheorem then pure info.type
    else return none
  -- A statement that concludes `False` has contradictory hypotheses on purpose.
  let relevant ← forallTelescope t fun xs b => do
    if b.isFalse || b.isAppOf ``Not then return false
    xs.anyM fun x => do isProp (← inferType x)
  return if relevant then some t else none

private def isContradictory (t : Expr) : TermElabM Bool := do
  for tac in [(← `(tactic| (simp_all; done))).raw, (← `(tactic| grind)).raw] do
    for split in [false, true] do
      if ← refutes t tac split then return true
  return false

set_option maxHeartbeats 0 in
run_cmd Command.liftTermElabM do
  let env ← getEnv
  for (n, expected) in [(``Planted.contradictory_order, true), (``Planted.Impossible, true),
      (``Planted.contradictory_structure, true), (``Planted.harmless, false)] do
    let some t ← statement? env n | throwError "No statement for {n}"
    unless (← isContradictory t) == expected do
      throwError "The search is broken: wrong answer for the planted {n}"
  let var (s : String) (d : Nat) : IO Nat :=
    return ((← IO.getEnv s).bind String.toNat?).getD d
  let shard ← var "SHARD" 0
  let shards ← var "SHARDS" 1
  let mut total : Nat := 0
  let mut checked : Nat := 0
  let mut found : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`GameTheoryLib).isPrefixOf mod do continue
    for n in data.constNames do
      if n.isInternalDetail then continue
      let some t ← statement? env n | continue
      total := total + 1
      unless total % shards == shard do continue
      checked := checked + 1
      if ← isContradictory t then
        found := found.push n
        IO.println s!"Contradictory hypotheses: {n} ({mod})"
  unless found.isEmpty do throwError "{found.size} statements have contradictory hypotheses"
  if checked < total / shards then throwError "Only {checked} of {total} statements were checked"
  IO.println s!"DONE {checked} of {total} statements, no contradiction found"
