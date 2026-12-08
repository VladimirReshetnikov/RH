import Lean.Meta.Tactic.Unfold
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsBlockGrid

/-!
# The cutoff floor and the source guards of the lifted configuration at a packed input

`NearRowsBlockGrid` uses the cofinal near bound for the configuration `liftInputs s`, whose programs
read the configuration `s` at the second coordinate `x` of the packed input `z = (k, x)`. Its two
source guards and its cutoff floor `cutoffWithPlaces (liftInputs s) (lift t)` are formulas and
terms of `z`. This module shows that they are the source guards and the cutoff floor of `s` read at
`x`, so that they can be supplied at the packed input of a node from data at the datum `x` alone.

* `lift_cutoff_with_places`: the identity of programs
  `lift (cutoffWithPlaces s t) = cutoffWithPlaces (liftInputs s) (lift t)`, an identity of syntax
  (substitution commutes with the defined terms). It is proved by unfolding the defined terms under
  the substitution (`block_nodes_subst_unfold`), except `PrimeRemainderPairScale.pairScaleFloor`,
  for which the commutation is the hypothesis `substPair` (see below);
* `floor_at_packed`: at the packed input `(k, x)` the lifted cutoff floor has the value of the
  cutoff floor of `s` at `x`;
* `subst_source`: substitution commutes with the source guard;
* `source_at_packed`: the source guard of the lifted configuration at `(k, x)` from the source
  guard of `s` at `x`.

## The hypothesis `substPair`

`substPair` is the substitution lemma of the scale floor of the two source charts:

  `Syn.subst σ (pairScaleFloor q m d J b) = pairScaleFloor (q σ) (m σ) (d σ) (J σ) (b σ)`

for every substitution `σ` and all terms. It is a statement about syntax, true for every term
built from the constructors, but `pairScaleFloor` reaches about 190 defined terms of the GRH tree
(the uniform centre cap, the character tables, the Taylor and Euler cutoffs, …), several of them
private, and none of them has a substitution lemma; unfolding them all under one substitution does
not finish in reasonable time and memory. The rest of `cutoffWithPlaces` (the cutoff floor, its
cost, the totient, the near and tolerance exponents, the place threshold) is unfolded here.

Not proved here: `substPair`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockNodesLift

open_ipra
open NearRowsBlockGrid (agree_lift lift liftInputs)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairScale (pairScaleFloor)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)

/-! ### Pushing a substitution through defined terms -/

open Lean Meta in
/-- Heads that the substitution lemmas of `block_nodes_subst_unfold` handle, that are kept folded,
or that are not definitions of terms. -/
def keptHead (env : Environment) (nm : Name) : Bool :=
  env.isProjectionFn nm ||
  nm == ``LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairScale.pairScaleFloor ||
  nm == ``LeanProofs.ConciseIPRA.PTm.zero || nm == ``LeanProofs.ConciseIPRA.PTm.succ ||
  nm == ``LeanProofs.ConciseIPRA.PTm.app || nm == ``LeanProofs.ConciseIPRA.Syn.var ||
  nm == ``LeanProofs.ConciseIPRA.Syn.subst || nm == ``LeanProofs.ConciseIPRA.Syn.shift ||
  nm == ``LeanProofs.IPRA.PTm.num || nm == ``LeanProofs.IPRA.PTm.pred ||
  nm == ``LeanProofs.IPRA.PTm.monus || nm == ``LeanProofs.IPRA.ap1 || nm == ``LeanProofs.IPRA.ap2 ||
  nm == ``HAdd.hAdd || nm == ``HMul.hMul || nm == ``HSub.hSub || nm == ``Matrix.vecCons ||
  nm == ``Matrix.vecEmpty || nm == ``OfNat.ofNat || nm == ``Fin.succ || nm == ``Fin.mk

open Lean Meta in
/-- The defined heads of the terms under a substitution in `e`. -/
partial def stuckHeads (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let rec scan (x : Expr) : StateT (NameSet × Array Name) MetaM Unit := do
    let fn := x.getAppFn.constName?
    let args := x.getAppArgs
    if fn == some ``LeanProofs.ConciseIPRA.Syn.subst && args.size >= 6 then
      if let some h := args[5]!.getAppFn.constName? then
        if !keptHead env h then
          if let some (.defnInfo _) := env.find? h then
            if !(← Meta.isInstance h) then
              let (seen, out) ← get
              if !seen.contains h then set (seen.insert h, out.push h)
    match x with
    | .app f a => scan f; scan a
    | .lam _ t b _ => scan t; scan b
    | .forallE _ t b _ => scan t; scan b
    | .letE _ t v b _ => scan t; scan v; scan b
    | .mdata _ b => scan b
    | .proj _ _ b => scan b
    | _ => pure ()
  let (_, (_, out)) ← (scan (← instantiateMVars e)).run ({}, #[])
  return out

/-- `block_nodes_subst_unfold [l₁, …]`: push a substitution through every defined term below it:
alternately simplify with the substitution lemmas of the term constructors and the extra lemmas
`lᵢ`, and unfold the defined terms on which a substitution is stuck, until nothing is stuck. -/
syntax "block_nodes_subst_unfold" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| block_nodes_subst_unfold $[[$ext,*]]?) => do
  let extra : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
    match ext with
    | some l => l.getElems
    | none => #[]
  let simpStep : TacticM Unit := do
    try
      evalTactic (← `(tactic| simp only [
        LeanProofs.ConciseIPRA.PTm.subst_app,
        LeanProofs.IPRA.RewriteTactics.subst_vecCons,
        LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
        LeanProofs.ConciseIPRA.Syn.subst_var,
        LeanProofs.ConciseIPRA.Syn.subst_subst,
        LeanProofs.ConciseIPRA.PTm.subst_zero,
        LeanProofs.ConciseIPRA.PTm.subst_succ,
        LeanProofs.IPRA.PTm.subst_num,
        LeanProofs.IPRA.PTm.subst_pred,
        LeanProofs.IPRA.PTm.subst_monus,
        LeanProofs.IPRA.PTm.subst_add,
        LeanProofs.IPRA.PTm.subst_mul,
        LeanProofs.IPRA.subst_ap1,
        LeanProofs.IPRA.subst_ap2, $extra,*]))
    catch _ => pure ()
  simpStep
  for _ in [:64] do
    let gs ← getGoals
    if gs.isEmpty then break
    let mut defs : Array Name := #[]
    let mut seen : NameSet := {}
    for g in gs do
      let ty ← instantiateMVars (← g.getType)
      for d in ← g.withContext (stuckHeads ty) do
        if !seen.contains d then
          seen := seen.insert d
          defs := defs.push d
    if defs.isEmpty then break
    let mut unfolded := false
    let mut nextGs : Array MVarId := #[]
    for g in gs do
      let mut curG := g
      for d in defs do
        let tgt ← instantiateMVars (← curG.getType)
        let res? ← try
            some <$> curG.withContext (Lean.Meta.unfold tgt d)
          catch _ => pure none
        if let some res := res? then
          if res.expr != tgt then
            curG ← Lean.Meta.applySimpResultToTarget curG tgt res
            unfolded := true
      nextGs := nextGs.push curG
    setGoals nextGs.toList
    if !unfolded then break
    simpStep

/-! ### The cutoff floor -/

/-- **The lifted cutoff floor is the lift of the cutoff floor**, given the substitution lemma
`substPair` of the scale floor of the two source charts. -/
theorem lift_cutoff_with_places
    (substPair : ∀ {k l : ℕ} (σ : Fin k → PTm l) (q m d J b : PTm k),
      Syn.subst σ (pairScaleFloor q m d J b) =
        pairScaleFloor (Syn.subst σ q) (Syn.subst σ m) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ b))
    (s : Inputs) (t : PTm 1) :
    lift (cutoffWithPlaces s t) = cutoffWithPlaces (liftInputs s) (lift t) := by
  unfold lift scalarAt
  block_nodes_subst_unfold [substPair]
  all_goals rfl

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The lifted cutoff floor at a packed input.** At `(k, x)` it has the value of the cutoff floor
of `s` at `x`. -/
theorem floor_at_packed
    (substPair : ∀ {k l : ℕ} (σ : Fin k → PTm l) (q m d J b : PTm k),
      Syn.subst σ (pairScaleFloor q m d J b) =
        pairScaleFloor (Syn.subst σ q) (Syn.subst σ m) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ b))
    (s : Inputs) (t : PTm 1) (k x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (cutoffWithPlaces (liftInputs s) (lift t)) (pairT k x) ≐
      scalarAt (cutoffWithPlaces s t) x := by
  rw [← lift_cutoff_with_places substPair]
  exact agree_lift (cutoffWithPlaces s t) k x

/-! ### The source guards -/

theorem subst_gcd {m : ℕ} (σ : Fin n → PTm m) (u v : PTm n) :
    Syn.subst σ (gcd u v) = gcd (Syn.subst σ u) (Syn.subst σ v) := by
  simp only [gcd, subst_ex2, PTm.subst_succ]

theorem subst_source {m : ℕ} (σ : Fin n → PTm m) (q d : PTm n) :
    (source q d).subst σ = source (Syn.subst σ q) (Syn.subst σ d) := by
  simp only [source, Fm.subst_and, Fm.subst_eq, subst_le, AnalyticNumberTheory.Fermat.subst_prime,
    subst_gcd, subst_ap1, PTm.subst_succ, PTm.subst_zero]

/-- **The source guard of the lifted configuration at a packed input**, from the source guard of
the configuration at the datum. -/
theorem source_at_packed (q d : PTm 1) (k x : PTm n)
    (h : Γ ⊢[PRAAx] source (scalarAt q x) (scalarAt d x)) :
    Γ ⊢[PRAAx] (source (lift q) (lift d)).subst (fun _ => pairT k x) := by
  have atX : Γ ⊢[PRAAx] (source q d).subst (fun _ => x) := by
    simpa only [subst_source, scalarAt] using h
  have moved : Γ ⊢[PRAAx] (source q d).subst (fun _ => sndT (pairT k x)) :=
    .eqSubst (source q d) (fun _ => x) (fun _ => sndT (pairT k x))
      (fun _ => (snd_pair k x).eqSymm) atX
  simpa only [subst_source, lift, scalarAt, Syn.subst_subst, subst_sndT, Syn.subst_var] using moved

#print axioms lift_cutoff_with_places
#print axioms floor_at_packed
#print axioms source_at_packed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockNodesLift
