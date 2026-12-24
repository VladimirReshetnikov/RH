import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDampedMonotone

/-! # The geometric factor of a binary-damped reciprocal

The factor lies in [0,1] on every natural input. Positivity of the
input is needed only when recovering the damped reciprocal. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRootScheduleOrder (binary_length_le_of_le_pow)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalNonnegativePowers (fraction_multiply fraction_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (m D u : PTm n) := geometric (m*D) (beta D u) one

ipra_subst factor [subst_geometric, subst_beta]

theorem factor_bounds (m D u : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero (factor m D u) ⋏ rationalLE (factor m D u) scalarOne := by
  have den := Common.one_le_mul _ _ (le_refl (Γ := Γ) one)
    (pw_one_le (Common.one_le_succ (m*D)) (beta D u))
  refine .andI (fraction_order zero one _ _ (le_refl one) den ?_)
    (fraction_order _ _ one one den (le_refl one) ?_)
  · exact le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _)
  · exact le_congr (.eqRefl _) (one_mul _).eqSymm
      (mul_le_mul_left one (pw_le_pw (beta D u) (le_succ_self (m*D))))

theorem factor_antitone (m D : PTm n) {u v : PTm n} (hu : Γ ⊢[PRAAx] le u v) :
    Γ ⊢[PRAAx] rationalLE (factor m D v) (factor m D u) :=
  geometric_antitone (m*D) (le_refl one) (le_refl one) (beta_mono D hu)

theorem factor_reciprocal (m D : PTm n) {u : PTm n} (hu : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] multiply (factor m D u) (fraction one u) ≐ damped m D u := by
  refine (fraction_multiply _ _ one u (Common.one_le_mul _ _ (le_refl one)
    (pw_one_le (Common.one_le_succ (m*D)) (beta D u))) hu).eqTrans ?_
  exact fraction_congr (Common.mul_one_right _) (by ipra_ring)

theorem factor_one (m D : PTm n) : Γ ⊢[PRAAx] factor m D one ≐ scalarOne := by
  have e : Γ ⊢[PRAAx] beta D one ≐ zero :=
    le_antisymm (binary_length_le_of_le_pow _ zero
      (le_congr (pw_base_one D).eqSymm (pw_zero two).eqSymm (le_refl one))) (zero_le _)
  have power (a : PTm n) : Γ ⊢[PRAAx] pw a (beta D one) ≐ one :=
    (congrAp2 powF e (.eqRefl a)).eqTrans (pw_zero a)
  exact fraction_congr (power (m*D)) ((one_mul _).eqTrans (power (succ (m*D))))

#print axioms factor_bounds
#print axioms factor_antitone
#print axioms factor_reciprocal
#print axioms factor_one

end LeanProofs.IPRA.Analysis.BinaryDamping
