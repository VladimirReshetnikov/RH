import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.CharacterPartners
import IPRADerivations.Algebra.FiniteSeries.WordRescale

/-! # A linear twist acts by a character on each degree

After i steps the degree-j coefficient acquires the weight (Z^j s)^i.
The input coefficient may be an unreduced code. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def linearTwist (q F R S d L Z s A i : PTm n) :=
  jetScale q F (wordLength d L) (pw s i)
    (wordRescale q F R S d L (coeffPower q F R S Z i) A)
omit [Coefficients] in
ipra_subst linearTwist [subst_jetScale,subst_wordLength,pw,subst_wordRescale,subst_coeffPower]

theorem linear_twist_at (q F R S d L Z s A i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hj : Γ ⊢[PRAAx] lt j (wordLength d L)) :
    let W := coeffPower q F R S Z (quo j (wordBlock d L))
    Γ ⊢[PRAAx] entry (linearTwist q F R S d L Z s A i) j ≐
      coeffMul q F R S (coeffPower q F R S (coeffMul q F R S W (coeffScalar q F R S s)) i)
        (entry A j) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_scale_at _ _ _ _ _ _ hj).eqTrans ?_
  refine (scalar_right_congr _ _ _ (word_rescale_at _ _ _ _ _ _ _ _ _ hj)).eqTrans ?_
  refine (coeff_scalar_left _ _ _ _ _ _ _ pos).eqSymm.eqTrans (mul_pair_congr _ _ _ _ ?_ (.eqRefl _))
  refine (scalar_right_congr _ _ _ (coeff_power_swap _ _ _ _ _ _ _ hq hF hR)).eqTrans (Prf.eqSymm ?_)
  refine (coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_scalar_power _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
  exact (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans
    (scalar_right_congr _ _ _ (coeff_power_unit _ _ _ _ _ _ hq hF hR))

#print axioms linear_twist_at

end LeanProofs.IPRA.Algebra.FiniteSeries
