import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAffineEstimate
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Core.RewriteTactics

/-! # A finite product estimate with additive errors

For h(i+1) ≤ c(i)h(i) + e(i), the main term uses the product of
the c(i). Any a(i) ≥ max(1,c(i)) gives a common bound on the growth
of every error term, even when some c(i) vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalAffineEstimate

open_ipra
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply)
open RationalFiniteProduct (product subst_product product_zero product_succ)
open RationalFiniteSum (sum subst_sum)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedInteger (normalize_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} (H C A E : PTm 2) (N x : PTm n)

def rows :=
  let i := var 0
  let y := Syn.shift x
  Fm.all (lt i (Syn.shift N) ⟶ step (inst2 H i y) (inst2 H (succ i) y)
    (inst2 C i y) (inst2 A i y) (inst2 E i y))

ipra_subst rows [Syn.shift_subst,Syn.subst_shift,subst_step,subst_inst2]

private theorem empty_sum (F : PTm 2) (y : PTm n) :
    Γ ⊢[PRAAx] sum F zero y ≐ scalarZero :=
  (RationalFiniteSum.sum_zero _ _).eqTrans (normalize_one _).eqSymm

theorem iterate (h : Γ ⊢[PRAAx] rows H C A E N x) :
    Γ ⊢[PRAAx] estimate (inst2 H N x) (inst2 H zero x)
      (product C N x) (product A N x) (sum E N x) := by
  ipra_binduct_upto N using [subst_estimate,subst_inst2,subst_product,subst_sum]
  · ipra_rw [product_zero C,product_zero A,empty_sum] using [subst_estimate]
    exact start _
  · ipra_step [ih,hi]
    ipra_rw [product_succ C,product_succ A,RationalFiniteSum.sum_succ] using [subst_estimate]
    exact advance ih (h.allOpen.wk2.impE hi)

theorem bound (h : Γ ⊢[PRAAx] rows H C A E N x) :
    Γ ⊢[PRAAx] rationalLE (inst2 H N x)
      (add (multiply (product C N x) (inst2 H zero x)) (multiply (product A N x) (sum E N x))) :=
  (iterate H C A E N x h).andE₂.andE₂

#print axioms iterate
#print axioms bound

end LeanProofs.IPRA.Analysis.RationalAffineEstimate
