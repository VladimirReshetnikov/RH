import IPRADerivations.Algebra.FiniteSeries.CharacterTable
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.DualFrame

/-! A single summand in the weighted pairing of two character tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factor_common (p F R S U A B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    let mul := coeffMul p F R S
    Γ ⊢[PRAAx] mul (mul U A) (mul U B) ≐ mul (mul A B) (mul U U) := by
  intro mul
  have pos := le_trans Common.one_le_two hp
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hp hF hR).eqTrans
    (Prf.eqTrans ?_ (coeff_mul_comm _ _ _ _ _ _ pos hF))
  refine Prf.eqTrans ?_ (coeff_mul_assoc _ _ _ _ _ _ _ hp hF hR).eqSymm
  refine mul_pair_congr _ _ _ _ (.eqRefl _) ?_
  exact (coeff_mul_assoc _ _ _ _ _ _ _ hp hF hR).eqSymm.eqTrans
    ((mul_pair_congr _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ pos hF) (.eqRefl _)).eqTrans
      (coeff_mul_assoc _ _ _ _ _ _ _ hp hF hR))

theorem character_pair (p F R S t m U X Y a j v h : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hj : Γ ⊢[PRAAx] lt j t) (hv : Γ ⊢[PRAAx] lt v t) (hh : Γ ⊢[PRAAx] lt h m) :
    Γ ⊢[PRAAx] crossTerm p F R S (characterTable p F R S t m U X)
      (characterTable p F R S t m U Y) (constantWeights m a) j v h ≐
      coeffScale p F a (coeffMul p F R S
        (coeffPower p F R S (coeffMul p F R S (entry Y j) (entry X v)) h)
        (coeffMul p F R S U U)) := by
  unfold crossTerm
  ipra_rw [constant_weight_at _ _ _ hh,coeff_power_product _ _ _ _ _ _ _ hp hF hR]
    using [subst_coeffScale,subst_coeffMul]
  refine scalar_right_congr _ _ _ ?_
  exact (mul_pair_congr _ _ _ _ (character_entry _ _ _ _ _ _ _ _ _ _ hh hj)
    (character_entry _ _ _ _ _ _ _ _ _ _ hh hv)).eqTrans (factor_common _ _ _ _ _ _ _ hp hF hR)

#print axioms character_pair

end LeanProofs.IPRA.Algebra.FiniteSeries
