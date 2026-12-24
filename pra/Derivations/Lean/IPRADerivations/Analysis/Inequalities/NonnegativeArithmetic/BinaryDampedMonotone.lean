import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDampedReciprocal
import IPRADerivations.Foundations.HistogramProductBound

/-! # Monotonicity of binary-damped reciprocal weights

Both a larger exponent and a larger positive denominator decrease the
geometric weight. No positivity assumption on the base numerator is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.NaturalHistogram (ratio_power)
open GaussianEuclideanDistanceName (fraction_order)
open GaussianRootScheduleOrder (binary_length_mono)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y i j q u : PTm n}

theorem beta_mono (D : PTm n) (hxy : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (beta D x) (beta D y) :=
  binary_length_mono (pw_le_pw D hxy)

theorem geometric_antitone (a : PTm n) (hx : Γ ⊢[PRAAx] le one x)
    (hxy : Γ ⊢[PRAAx] le x y) (hij : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] rationalLE (geometric a j y) (geometric a i x) := by
  refine fraction_order _ _ _ _
    (Common.one_le_mul _ _ (le_trans hx hxy) (pw_one_le (Common.one_le_succ a) j))
    (Common.one_le_mul _ _ hx (pw_one_le (Common.one_le_succ a) i)) ?_
  exact le_congr (by ipra_ring) (by ipra_ring)
    (Common.mul_le_mul hxy (ratio_power (le_succ_self a) hij))

theorem damped_antitone (m D : PTm n) (hx : Γ ⊢[PRAAx] le one x)
    (hxy : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] rationalLE (damped m D y) (damped m D x) :=
  geometric_antitone (m*D) hx hxy (beta_mono D hxy)

theorem product_below (m D : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hu : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] rationalLE (multiply (damped m D q) (damped m D u)) (damped m D u) :=
  rationalLE_congr (geometric_mul (m*D) (beta D q) (beta D u) hq hu).eqSymm (.eqRefl _)
    (geometric_antitone (m*D) hu (le_congr (one_mul u) (.eqRefl _) (mul_le_mul_right u hq))
      (le_add_left (beta D u) (beta D q)))

#print axioms beta_mono
#print axioms geometric_antitone
#print axioms damped_antitone
#print axioms product_below

end LeanProofs.IPRA.Analysis.BinaryDamping
