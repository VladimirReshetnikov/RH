import IPRADerivations.Algebra.FiniteSeries.ShiftDilationAction
import IPRADerivations.Algebra.FiniteSeries.ClassZeroInverse
import IPRADerivations.Algebra.FiniteSeries.VelocityLeading

/-! # The first inverse-velocity coefficient after shifted dilation

For I = p − 1, suppose p Tₚ = pᵖ Bᵢ, Wᵢ = −Bᵢ and
Xⁱ Tₚ = pᵖ Yₚ. Moving these three equalities through the coefficient
operations gives pᵖ Xⁱ Wᵢ = pᵖ⁺¹ (−Yₚ) without any cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem velocity_shift_row (q F R S p B W T ρ Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (norm : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) B ≐ coeffScale q F one B)
    (row : Γ ⊢[PRAAx] coeffScale q F (pw p p) (coeffMul q F R S (coeffUnit q F R S) B) ≐
      coeffScale q F p T)
    (inv : Γ ⊢[PRAAx] coeffScale q F one W ≐ coeffScale q F (pred q) B)
    (dil : Γ ⊢[PRAAx] coeffMul q F R S ρ T ≐ coeffScale q F (pw p p) Y) :
    Γ ⊢[PRAAx] coeffScale q F (pw p p) (coeffMul q F R S ρ W) ≐
      coeffScale q F (pw p (succ p)) (coeffScale q F (pred q) Y) := by
  have move (A : PTm n) : Γ ⊢[PRAAx] coeffScale q F (pw p p) (coeffScale q F one A) ≐
      coeffScale q F (pw p p) A := by
    refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
    ipra_rw [Common.mul_one_right] using [subst_coeffScale]
  have head := (move B).eqSymm.eqTrans ((scalar_right_congr q F _ norm.eqSymm).eqTrans row)
  have swap : Γ ⊢[PRAAx] coeffScale q F (pw p p) (coeffScale q F (pred q) B) ≐
      coeffScale q F (pred q) (coeffScale q F (pw p p) B) := by
    ipra_rw [scale_mul _ _ _ _ _ hq,scale_mul _ _ _ _ _ hq,mul_comm (pred q) (pw p p)]
      using [subst_coeffScale]
  have sign := (move W).eqSymm.eqTrans ((scalar_right_congr _ _ _ inv).eqTrans
    (swap.eqTrans (scalar_right_congr _ _ _ head)))
  refine (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqSymm.eqTrans
    ((mul_pair_congr _ _ _ _ (.eqRefl _) sign).eqTrans ?_)
  ipra_rw [coeff_scalar_right _ _ _ _ _ _ _ hq hF,coeff_scalar_right _ _ _ _ _ _ _ hq hF,
    dil,scale_mul _ _ _ _ _ hq,scale_mul _ _ _ _ _ hq,scale_mul _ _ _ _ _ hq,pw_succ]
    using [subst_coeffScale,subst_coeffMul]
  have e : Γ ⊢[PRAAx] pred q * p * pw p p ≐ pw p p * p * pred q := by ipra_ring
  ipra_rw [e] using [subst_coeffScale]

theorem velocity_shift_leading (q F R S p d T B W X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hp : Γ ⊢[PRAAx] le one p) (live : Γ ⊢[PRAAx] le p d)
    (row : Γ ⊢[PRAAx] coeffScale q F (pw p (succ (pred p)))
      (coeffMul q F R S (coeffUnit q F R S) (entry B (pred p))) ≐
        coeffScale q F (succ (pred p)) (entry T (succ (pred p))))
    (inv : Γ ⊢[PRAAx] coeffScale q F one (entry W (pred p)) ≐
      coeffScale q F (pred q) (entry B (pred p)))
    (norm : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (entry B (pred p)) ≐
      coeffScale q F one (entry B (pred p)))
    (dil : Γ ⊢[PRAAx] shiftRescale q F R S (succ d) X T ≐ jetDilation q F (succ d) p Y) :
    Γ ⊢[PRAAx] coeffScale q F (pw p p) (coeffMul q F R S
      (coeffPower q F R S X (pred p)) (entry W (pred p))) ≐
        coeffScale q F (pw p (succ p)) (coeffScale q F (pred q) (entry Y p)) := by
  have index := Common.pos_of_one_le hp
  have e : Γ ⊢[PRAAx] monus p one ≐ pred p := by
    refine succ_inj (Prf.eqTrans ?_ ((eq_add_of_le hp).eqSymm.eqTrans index))
    ipra_ring
  ipra_rw [index.eqSymm] at row using [pw,subst_coeffScale,subst_entry]
  refine velocity_shift_row _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF norm row inv ?_
  have hi := Common.lt_succ_of_le live
  refine (mul_pair_congr _ _ _ _ (coeff_power_congr _ _ _ _ (.eqRefl _) e.eqSymm)
    (.eqRefl _)).eqTrans ?_
  exact (shift_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm.eqTrans
    ((entry_congr dil (.eqRefl _)).eqTrans (jet_dilation_at _ _ _ _ _ _ hi))

#print axioms velocity_shift_leading

end LeanProofs.IPRA.Algebra.FiniteSeries
