import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.GeometricExponentGap
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.GeometricHalfLife
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledFractionGap

/-! # Geometrically weighted reciprocals

Before choosing the exponent as a function of the denominator, separate
exact multiplication, the loss from rounding, and decay over full blocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order subst_fraction)
open RationalNonnegativePowers (fraction_multiply fraction_congr)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b D m j k x y z : PTm n}

def geometric (a k z : PTm n) := fraction (pw a k) (z * pw (succ a) k)

ipra_subst geometric [subst_fraction]

theorem geometric_mul (a i j : PTm n)
    (hx : Γ ⊢[PRAAx] le one x) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] multiply (geometric a i x) (geometric a j y) ≐ geometric a (i+j) (x*y) := by
  refine (fraction_multiply _ _ _ _
    (Common.one_le_mul _ _ hx (pw_one_le (Common.one_le_succ a) i))
    (Common.one_le_mul _ _ hy (pw_one_le (Common.one_le_succ a) j))).eqTrans ?_
  refine fraction_congr (pw_add a i j).eqSymm ?_
  ipra_rw [pw_add (succ a)]
  ipra_ring

theorem geometric_close (hm : Γ ⊢[PRAAx] le one m)
    (hD : Γ ⊢[PRAAx] le one D) (hz : Γ ⊢[PRAAx] le one z)
    (lo : Γ ⊢[PRAAx] le j k) (hi : Γ ⊢[PRAAx] le k (j+m)) :
    Γ ⊢[PRAAx] rationalLE (geometric (m*D) k z) (geometric (m*D) j z) ⋏
      rationalLE (geometric (m*D) j z) (add (geometric (m*D) k z) (fraction one (D*z))) := by
  have gap := geometric_gap D hm lo hi
  exact RationalScaledFractionGap.scaled_gap (pw_one_le (Common.one_le_succ _) _)
    (pw_one_le (Common.one_le_succ _) _) hD hz gap.andE₁ gap.andE₂

theorem geometric_tail (ha : Γ ⊢[PRAAx] le one a) (hz : Γ ⊢[PRAAx] le one z)
    (hj : Γ ⊢[PRAAx] le (a*b) j) :
    Γ ⊢[PRAAx] rationalLE (geometric a j z) (fraction one (pw two b * z)) := by
  refine fraction_order _ _ _ _ (Common.one_le_mul _ _ hz (pw_one_le (Common.one_le_succ _) _))
    (Common.one_le_mul _ _ (pw_one_le Common.one_le_two _) hz) ?_
  ipra_le 𝔞 z * sl (blocks ha hj)

#print axioms geometric_mul
#print axioms geometric_close
#print axioms geometric_tail

end LeanProofs.IPRA.Analysis.BinaryDamping
