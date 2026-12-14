import IPRADerivations.Algebra.FiniteSeries.CharacterPair
import IPRADerivations.Algebra.FiniteSeries.ConstantFold
import IPRADerivations.Algebra.FiniteSeries.GeometricCoefficients
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! # Diagonal and off-diagonal sums of scaled character products -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_power_square (p F R S U : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S U two ≐
      coeffMul p F R S (coeffUnit p F R S) (coeffMul p F R S U U) := by
  refine (coeff_power_succ _ _ _ _ _ _).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (coeff_power_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl _))
    (.eqRefl _)).eqTrans (coeff_mul_assoc _ _ _ _ _ _ _ hp hF hR)

variable [ModularCoefficients]

theorem character_diagonal (p F R S t m U X Y a j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hj : Γ ⊢[PRAAx] lt j t)
    (inv : Γ ⊢[PRAAx] coeffMul p F R S (entry Y j) (entry X j) ≐ coeffUnit p F R S) :
    Γ ⊢[PRAAx] crossGram p F R S (characterTable p F R S t m U X)
      (characterTable p F R S t m U Y) (constantWeights m a) m j j ≐
        coeffScale p F (m*a) (coeffPower p F R S U two) := by
  apply fold_constant_scale _ _ _ _ _ _ _ (le_trans Common.one_le_two hp)
  ipra_enter [hh] with [hp,hF,hR,hj,inv] using [pw,subst_crossGramData,subst_characterTable,
    subst_constantWeights,subst_coeffMul,subst_coeffUnit,subst_entry,subst_coeffPower]
  refine (cross_term_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (character_pair _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR hj hj hh).eqTrans ?_
  refine scalar_right_congr _ _ _ (Prf.eqTrans ?_ (coeff_power_square _ _ _ _ _ hp hF hR).eqSymm)
  exact mul_pair_congr _ _ _ _ ((coeff_power_congr _ _ _ _ inv (.eqRefl _)).eqTrans
    (coeff_unit_power _ _ _ _ _ hp hF hR)) (.eqRefl _)

theorem character_off_diagonal (p F R S t m U X Y a j v D : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hj : Γ ⊢[PRAAx] lt j t) (hv : Γ ⊢[PRAAx] lt v t)
    (period : Γ ⊢[PRAAx] coeffPower p F R S (coeffMul p F R S (entry Y j) (entry X v)) m ≐
      coeffUnit p F R S)
    (sep : Γ ⊢[PRAAx] D ≐ coeffAdd p F (coeffUnit p F R S)
      (coeffMul p F R S (coeffMul p F R S (entry Y j) (entry X v)) D)) :
    Γ ⊢[PRAAx] crossGram p F R S (characterTable p F R S t m U X)
      (characterTable p F R S t m U Y) (constantWeights m a) m j v ≐ coeffZero p F := by
  have pos := le_trans Common.one_le_two hp
  have geo := geom_sum_zero _ _ _ _ _ _ _ hp hF hR period sep
  refine Prf.eqTrans (Prf.eqSymm (fold_action geomBody crossGramBody p F R S a
    (coeffMul p F R S U U) m (geomArgs p F R S (coeffMul p F R S (entry Y j) (entry X v))) _ pos ?_)) ?_
  · ipra_enter [hh] with [hp,hF,hR,pos,hj,hv] using [pw,subst_crossGramData,subst_characterTable,
      subst_constantWeights,subst_coeffMul,subst_entry,subst_geomArgs]
    refine Prf.eqTrans ?_ (cross_term_at _ _ _ _ _ _ _ _ _ _).eqSymm
    refine Prf.eqTrans ?_ (character_pair _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR hj hv hh).eqSymm
    exact scalar_right_congr _ _ _ ((mul_pair_congr _ _ _ _ (.eqRefl _) (geom_at _ _ _ _ _ _)).eqTrans
      (coeff_mul_comm _ _ _ _ _ _ pos hF))
  exact (scalar_right_congr _ _ _ ((mul_pair_congr _ _ _ _ (.eqRefl _) geo).eqTrans
    (empty_product _ _ _ _ _))).eqTrans (scalar_zero_vec _ _ _)

#print axioms coeff_power_square
#print axioms character_diagonal
#print axioms character_off_diagonal

end LeanProofs.IPRA.Algebra.FiniteSeries
