import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal
import IPRADerivations.Core.InductTactics

/-! Cut a Gaussian rational off at an integral radius. The norm checker
preserves the original code within the closed disk and returns zero outside. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalMetric

open_ipra
open ComplexLogarithmRemainder (normSq_zero)
open GaussianRationalHorner (qzero subst_qzero zero_represents)
open GaussianRationalReciprocal (bound_congr)
open RationalArithmetic (select select_one select_zero subst_select)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cut (w A : PTm n) := select (check w A one) qzero w

ipra_subst cut [subst_select,check,subst_ap3,subst_qzero]

theorem cut_eq {w A : PTm n} (h : Γ ⊢[PRAAx] bounded w A one) :
    Γ ⊢[PRAAx] cut w A ≐ w :=
  select_one _ _ _ ((checker_reflection w A one).iffMpr h)

theorem cut_bounded (w A : PTm n) : Γ ⊢[PRAAx] bounded (cut w A) A one := by
  ipra_cases (checker_boolean w A one) as [miss,hit]
  · refine bound_congr (select_zero _ qzero w miss).eqSymm (.eqRefl _) (.eqRefl _) ?_
    exact bounded_of_same_denominator (le_refl one) (zero_represents one)
      (le_congr normSq_zero.eqSymm (.eqRefl _) (zero_le _))
  · have h := (checker_reflection w A one).iffMp hit
    exact bound_congr (cut_eq h).eqSymm (.eqRefl _) (.eqRefl _) h

#print axioms subst_cut
#print axioms cut_eq
#print axioms cut_bounded

end LeanProofs.IPRA.Analysis.GaussianRationalMetric
