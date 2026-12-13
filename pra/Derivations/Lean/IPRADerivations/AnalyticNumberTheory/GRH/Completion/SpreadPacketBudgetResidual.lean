import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitLinks

/-! Measure the link directly in the cleared panel. At every mask the Gaussian integer residual then vanishes, including after both restrictions and both finite summations. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq normSq_eval re im code subst_normSq)
open SpreadLinkEnergy (gap subst_gap row coefficient read energy)
open SpreadResidueCount (total restrict restrict_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_gap (a : PTm n) :
    Γ ⊢[PRAAx] normSq (gap a a) ≐ zero := by
  apply deriveNat
  simp only [gap,normSq_eval,ComplexLogarithmRemainder.eval_re_code,
    ComplexLogarithmRemainder.eval_im_code,ZT.toZ_sub,Q.mk_zero,map_zero]
  ring

theorem zero_row (A : PTm 2) (s y : PTm n) :
    Γ ⊢[PRAAx] inst2 (coefficient (gap A A)) s y ≐ zero := by
  rw [read]
  unfold row
  apply sum_zero_of_bounded
  ipra_enter [_hi]
  simp only [inst2,subst_normSq,subst_gap]
  exact same_gap _

theorem zero_energy (A f h : PTm 2) (G y z u : PTm n) :
    Γ ⊢[PRAAx] energy (gap A A) f h G y z u ≐ zero := by
  unfold energy total
  apply sum_zero_of_bounded
  ipra_enter [_hi]
  ipra_rw [restrict_at _ h,restrict_at _ f,zero_row]
  ipra_ring

#print axioms same_gap
#print axioms zero_row
#print axioms zero_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
