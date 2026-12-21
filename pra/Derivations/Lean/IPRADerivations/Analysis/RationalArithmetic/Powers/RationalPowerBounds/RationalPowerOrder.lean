import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws
import IPRADerivations.Core.InductTactics

/-! # Positivity and monotonicity of powers of signed rational codes -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPowerOrder

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE rationalLE_congr reflexive subst_rationalLE)
open RationalDivision (positive subst_positive)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero)
open RationalOrderLaws (positive_congr positive_nonneg positive_mul product_nonneg rationalLE_mul_nonneg)
open RationalRepresentationOrder (positive_natCode_of_pos scalar_one_positive)
open RationalScalarPowerGaussianEmbedding (power powerF power_zero power_succ subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_congr_term {a a' k k' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] power a k ≐ power a' k' :=
  congrAp2 powerF hk ha

theorem positive_power (a k : PTm n) (ha : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] positive (power a k) := by
  ipra_induct k using [subst_positive, subst_power]
  · exact positive_congr (power_zero a).eqSymm scalar_one_positive
  ipra_step [ih] with [ha] using [subst_positive, subst_power]
  exact positive_congr (power_succ _ _).eqSymm (positive_mul ih ha)

/-- Includes the empty power `0^0 = 1`. -/
theorem positive_natCode_pow (m : PTm n) :
    Γ ⊢[PRAAx] positive (power (natCode m) m) := by
  ipra_cases lt_or_le zero m as [hm,hz]
  · exact positive_power _ _ (positive_natCode_of_pos hm)
  · have e := power_congr_term (.eqRefl (natCode m)) (le_antisymm hz (zero_le m))
    exact positive_congr (e.eqTrans (power_zero _)).eqSymm scalar_one_positive

theorem rational_power_nonneg {a : PTm n} (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (k : PTm n) : Γ ⊢[PRAAx] rationalLE scalarZero (power a k) := by
  ipra_induct k using [subst_rationalLE, subst_scalarZero, subst_power]
  · exact rationalLE_congr (.eqRefl _) (power_zero _).eqSymm (positive_nonneg scalar_one_positive)
  ipra_step [ih] with [ha] using [subst_rationalLE, subst_scalarZero, subst_power]
  exact rationalLE_congr (.eqRefl _) (power_succ _ _).eqSymm (product_nonneg ih ha)

theorem rational_power_monotone {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a) (hab : Γ ⊢[PRAAx] rationalLE a b) (k : PTm n) :
    Γ ⊢[PRAAx] rationalLE (power a k) (power b k) := by
  ipra_induct k using [subst_rationalLE, subst_power]
  · exact rationalLE_congr (power_zero a).eqSymm (power_zero b).eqSymm (reflexive scalarOne)
  ipra_step [ih] with [ha, hab] using [subst_rationalLE, subst_scalarZero, subst_power]
  exact rationalLE_congr (power_succ _ _).eqSymm (power_succ _ _).eqSymm
    (rationalLE_mul_nonneg (rational_power_nonneg ha _) ha ih hab)

#print axioms positive_power
#print axioms positive_natCode_pow
#print axioms rational_power_monotone

end LeanProofs.IPRA.Analysis.RationalPowerOrder
