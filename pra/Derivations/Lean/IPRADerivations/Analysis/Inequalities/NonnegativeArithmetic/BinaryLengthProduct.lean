import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder
import IPRADerivations.Foundations.ExponentOrder

/-! # Binary lengths of powers and products

The dyadic exponent of a product is at most the sum of the two exponents.
For positive factors, rounding each power separately costs at most two bits.
The common exponent D may be zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.ExponentOrder (exponent_le_of_unit_le)
open GaussianRootSchedule (binaryLength subst_binaryLength binary_length_correct binary_length_double)
open GaussianRootScheduleOrder (binary_length_le_of_le_pow unit_mul_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def beta (D u : PTm n) := binaryLength (pw u D)

ipra_subst beta [subst_binaryLength]

theorem beta_mul_le (D u v : PTm n) :
    Γ ⊢[PRAAx] le (beta D (u*v)) (beta D u + beta D v) :=
  binary_length_le_of_le_pow _ _ (le_congr (pw_mul_bases u v D).eqSymm (.eqRefl _)
    (unit_mul_bound (binary_length_correct _).andE₁ (binary_length_correct _).andE₁))

theorem add_le_beta_mul (D : PTm n) {u v : PTm n}
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] le (beta D u + beta D v) (beta D (u*v) + two) := by
  have upper := Common.mul_le_mul (binary_length_double _ (pw_one_le hu D))
    (binary_length_double _ (pw_one_le hv D))
  apply exponent_le_of_unit_le
  refine le_congr (pw_add _ _ _).eqSymm (pw_add _ _ _).eqSymm (le_trans upper ?_)
  refine le_congr ?_ (congrMul (.eqRefl _) (Common.pw_two two).eqSymm)
    (mul_le_mul_right (two*two) (binary_length_correct (pw (u*v) D)).andE₁)
  exact (congrMul (pw_mul_bases u v D) (.eqRefl _)).eqTrans (by ipra_ring)

theorem le_beta (D : PTm n) {k u : PTm n} (hk : Γ ⊢[PRAAx] le (pw two k) u) :
    Γ ⊢[PRAAx] le (k*D) (beta D u) :=
  exponent_le_of_unit_le (le_trans (le_congr (pw_pow two k D) (.eqRefl _) (pw_le_pw D hk))
    (binary_length_correct _).andE₁)

#print axioms beta_mul_le
#print axioms add_le_beta_mul
#print axioms le_beta

end LeanProofs.IPRA.Analysis.BinaryDamping
