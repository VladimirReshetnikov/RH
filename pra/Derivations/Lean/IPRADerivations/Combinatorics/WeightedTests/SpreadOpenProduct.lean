import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenExponent
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Core.ProdLemmas

/-! # Open-cell frame comparison over all places

Each place contributes a common binary and scale factor. Multiplying
the inequalities adds their exponents without cancelling any frame term. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def placeCosts (A G B H d K L : PTm 2) (y f t k b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    le (inst2 A (var 0) (Syn.shift y)*inst2 G (var 0) (Syn.shift y)*
        pw (inst2 L (var 0) (Syn.shift y)) two)
      (inst2 B (var 0) (Syn.shift y)*inst2 H (var 0) (Syn.shift y)*
        pw (inst2 d (var 0) (Syn.shift y)) two*pw (inst2 K (var 0) (Syn.shift y)) two*
        (pw two (Syn.shift k)*pw (Syn.shift b) (lossAt (Syn.shift t)))))

ipra_subst placeCosts [Syn.subst_shift,Syn.shift_subst,subst_lossAt]

private theorem product_step {a g l c h r s A G L B H d K k b e f : PTm n}
    (ih : Γ ⊢[PRAAx] le (a*g*pw l two)
      (c*h*pw r two*pw s two*(pw two (k*f)*pw b (e*f))))
    (p : Γ ⊢[PRAAx] le (A*G*pw L two) (B*H*pw d two*pw K two*(pw two k*pw b e))) :
    Γ ⊢[PRAAx] le (a*A*(g*G)*pw (l*L) two)
      (c*B*(h*H)*pw (r*d) two*pw (s*K) two*(pw two (k*succ f)*pw b (e*succ f))) :=
  le_congr (by ipra_pow_eq) (by ipra_pow_eq) (Common.mul_le_mul ih p)

theorem open_product {A G B H d K L : PTm 2} {y f t k b : PTm n}
    (h : Γ ⊢[PRAAx] placeCosts A G B H d K L y f t k b) :
    Γ ⊢[PRAAx] le (ap2 (prodF A) f y*ap2 (prodF G) f y*pw (ap2 (prodF L) f y) two)
      (ap2 (prodF B) f y*ap2 (prodF H) f y*pw (ap2 (prodF d) f y) two*
        pw (ap2 (prodF K) f y) two*(pw two (k*f)*pw b (lossAt t*f))) := by
  ipra_binduct_upto f using [subst_lossAt]
  · ipra_rw* [prod_zero]
    exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (le_refl one)
  · ipra_step [ih,hi] using [subst_lossAt]
    ipra_rw [prod_succ A,prod_succ G,prod_succ L,prod_succ B,prod_succ H,
      prod_succ d,prod_succ K] using [subst_lossAt]
    exact product_step ih (h.allOpen.wk2.impE hi)

#print axioms open_product

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
