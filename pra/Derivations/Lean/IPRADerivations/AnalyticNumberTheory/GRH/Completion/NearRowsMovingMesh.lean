import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsMovingClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsCofinal

/-! At the cofinal scale, the moving arithmetic source meets all
harmonic mesh and horizon requirements for the packed cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMovingMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength subst_binaryLength)
open NearRowsCofinal (cutoffCoordinate movingSource)
open NearRowsMeshBudget (fixed subst_fixed)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedNearBound (nearSource)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)

theorem fixed_at {Γ : List (Fm PTm 1)} (s : Inputs) (k t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) k) :
    let g := nearSource (atNear s k t) k
    Γ ⊢[PRAAx] fixed g.mesh g.horizon (binaryLength k) := by
  intro g
  let a := (atNear s k t).geometry.scale
  let e := succ (nearExponent t)
  have data := cofinal_guards s k t large
  have size := data.andE₂.andE₂.andE₂.andE₂.andE₂
  have ha : Γ ⊢[PRAAx] le two a :=
    le_trans (le_of_eq_add (d := num 62499) (by ipra_ring)) size.andE₁
  have he : Γ ⊢[PRAAx] le e a := le_trans
    (le_congr (one_mul e) (.eqRefl _) (mul_le_mul_right e (Common.one_le_succ (num 999999))))
    size.andE₂
  have core := NearRowsMovingClock.paired (Γ := Γ) (atNear s k t) (var 0) e k
  simp only [DecayGridConcrete.scalarAt_var] at core
  exact core ha he (le_of_lt data.andE₁.andE₂)

theorem at_cutoff {n : ℕ} {Γ : List (Fm PTm n)} (s : Inputs) (t : PTm 1) (G : Fm PTm 1)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (k x : PTm n) (guard : Γ ⊢[PRAAx] G.subst (fun _ => pairT k x)) :
    let g := movingSource s t
    Γ ⊢[PRAAx] fixed (scalarAt g.mesh (pairT k x)) (scalarAt g.horizon (pairT k x))
      (binaryLength k) := by
  intro g
  have raw := fixed_at s cutoffCoordinate t (le_trans (le_add_right _ _) large)
  have moved := raw.subst (fun _ => pairT k x)
  simp only [List.map, subst_fixed, subst_binaryLength, cutoffCoordinate, subst_fstT,
    Syn.subst_var] at moved
  have paid := (Prf.impI moved).ofNil.impE guard
  ipra_rw [fst_pair k x] at paid using [subst_fixed,subst_binaryLength]
  exact paid

#print axioms at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMovingMesh
