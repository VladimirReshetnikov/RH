import IPRADerivations.Algebra.DividedPowers.CurveInvariant
import IPRADerivations.Algebra.FiniteSeries.BinomialInitial

/-! # The translated cubic in divided powers

At degree zero the initial conditions kill every term on both
sides. The differential equations give all positive degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_cubic_zero (q F R S a H : PTm n)
    (init : Γ ⊢[PRAAx] entry H zero ≐ curveInitial q F R S) :
    Γ ⊢[PRAAx] curveLeft q F R S a H zero ≐ curveRight q F R S H zero := by
  have xi := readX_row init
  have yi := readY_row init
  refine (sum_congr _ _ (binomial_zero_right _ _ _ _ _ _ _ _ yi)
    ((mul_pair_congr _ _ _ _ (.eqRefl _) (binomial_zero_right _ _ _ _ _ _ _ _ yi)).eqTrans
      (empty_product _ _ _ _ _))).eqTrans ?_
  exact (sum_congr _ _ ((mul_pair_congr _ _ _ _ (.eqRefl _) xi).eqTrans (empty_product _ _ _ _ _))
    (binomial_zero_right _ _ _ _ _ _ _ _ xi)).eqSymm

variable [ModularCoefficients]

theorem curve_cubic (q F R S a b N H i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] curveLeft q F R S a H i ≐ curveRight q F R S H i := by
  ipra_cases (zero_or_succ i) as [z,s] with [hq,hF,hR,eqs,hi]
  · ipra_rw [z] using [subst_curveLeft,subst_curveRight]
    exact curve_cubic_zero _ _ _ _ _ _ eqs.andE₁
  · ipra_rw [s] using [subst_curveLeft,subst_curveRight]
    exact curve_cubic_succ _ _ _ _ _ _ _ _ _ hq hF hR eqs (le_congr s (.eqRefl _) hi)

theorem curve_history_cubic (q F R S a b N i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] le i N) :
    let H := curveHistory q F R S a b N
    Γ ⊢[PRAAx] curveLeft q F R S a H i ≐ curveRight q F R S H i :=
  curve_cubic _ _ _ _ _ _ _ _ _ hq hF hR (curve_history_equations _ _ _ _ _ _ _) hi

#print axioms curve_cubic_zero
#print axioms curve_cubic
#print axioms curve_history_cubic

end LeanProofs.IPRA.Algebra.DividedPowers
