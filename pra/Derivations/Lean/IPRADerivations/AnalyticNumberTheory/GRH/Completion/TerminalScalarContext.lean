import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalMaximalContext
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScalarElevenCofinal

/-! Select the multiplier separately in each complete case.
Transfer to the near bound before leaving the case, since that
bound no longer mentions the multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalContext

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open NearRowsNodes (nearPower near_power_cutoff_congr subst_nearPower)
open NearRowsCofinal (cutoffCoordinate movingNeg movingPos movingPower movingSource)
open ScalarElevenCofinal (scalarAtCutoff11 near_bound_of_scalar11)

variable (s : Inputs) (t : PTm 1) (G : Fm PTm 1)

def nearRow :=
  nearPower (movingSource s t) cutoffCoordinate t (var 0)
    (scalarAt (movingNeg s t) (var 0)) (scalarAt (movingPos s t) (var 0))

/-- A choice in Lean. The term and all proofs supporting its use
may depend on the entire maximal consistent family. -/
def localScalar : Prop :=
  ∀ T : Set (Fm PTm 1), Maximal Consistent T → G ∈ T →
    ∃ M : PTm 1, le one M ∈ T ∧ scalarAtCutoff11 s t M ∈ T

/-- The scalar witness is needed only inside the current maximal context. -/
theorem near_of_scalar
    (src : [G] ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    {T : Set (Fm PTm 1)} (max : Maximal Consistent T) (hG : G ∈ T)
    (witness : ∃ M : PTm 1, le one M ∈ T ∧ scalarAtCutoff11 s t M ∈ T) :
    nearRow s t ∈ T := by
  obtain ⟨M,hM,row⟩ := witness
  let Δ := [le one M, scalarAtCutoff11 s t M, G]
  have keep : Uses T Δ := by simp [Δ,Uses,hG,hM,row]
  exact close max keep (near_bound_of_scalar11 s cutoffCoordinate t M
    src.andE₁.wk.wk src.andE₂.wk.wk large.wk.wk Prf.hyp0 Prf.hyp1)

theorem of_local_scalar
    (src : [G] ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (localProof : localScalar s t G) :
    [G] ⊢[PRAAx] nearRow s t := by
  refine of_maximal (le_QF _ _) ?_
  intro T max guard
  have hG := guard G List.mem_cons_self
  exact near_of_scalar s t G src large max hG (localProof T max hG)

theorem moving_at (proof : [G] ⊢[PRAAx] nearRow s t)
    {n : ℕ} {Δ : List (Fm PTm n)} (k x : PTm n)
    (guard : Δ ⊢[PRAAx] G.subst (fun _ => pairT k x)) :
    Δ ⊢[PRAAx] movingPower s t k x := by
  have moved := proof.subst (fun _ => pairT k x)
  simp only [List.map, nearRow, subst_nearPower, subst_scalarAt, Syn.subst_var,
    cutoffCoordinate, subst_fstT] at moved
  exact near_power_cutoff_congr _ _ _ _ _ _ _ (fst_pair k x) ((Prf.impI moved).ofNil.impE guard)

#print axioms near_of_scalar
#print axioms of_local_scalar
#print axioms moving_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalContext
