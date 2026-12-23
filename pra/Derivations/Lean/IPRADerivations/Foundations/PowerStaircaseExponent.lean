import IPRADerivations.Foundations.PowerStaircase
import IPRADerivations.Foundations.ProductPowers
import IPRADerivations.Foundations.TriangleWeights

/-! # The exponent of a product of consecutive powers

The product up to but excluding i has exponent 0 + ⋯ + (i−1).
For a square radix we can express the same product in the original
base without division or a positivity assumption. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PowerStaircase

open_ipra
open TriangleWeights (tri)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem staircase_eq_pw_tri (q i : PTm n) :
    Γ ⊢[PRAAx] staircase q i ≐ pw q (tri i) := by
  unfold staircase tri
  refine prod_pw_of powers SumLinear.idB (.allI (.impI ?_))
  have at_index (j x : PTm (n+1)) : inst2 powers j x = pw x j := by simp [inst2,powers]
  rw [at_index, SumLinear.inst2_idB]
  exact .eqRefl _

theorem square_radix {p b z q : PTm n} (i : PTm n)
    (hz : Γ ⊢[PRAAx] z ≐ pw p b) (hq : Γ ⊢[PRAAx] q ≐ z*z) :
    Γ ⊢[PRAAx] staircase q i ≐ pw p (two*b*tri i) := by
  refine (staircase_eq_pw_tri q i).eqTrans ?_
  refine (congrAp2 powF (.eqRefl _) (hq.eqTrans (congrMul hz hz))).eqTrans ?_
  ipra_pow_eq

#print axioms staircase_eq_pw_tri
#print axioms square_radix

end LeanProofs.IPRA.Foundations.PowerStaircase
