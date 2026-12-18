import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularGroup

/-! Use a common pair of multipliers for translations and
conjugations. The second multiplier composes in reverse order. -/

set_option autoImplicit false
set_option maxHeartbeats 415000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twoSided (p N s a b x : PTm n) := product p N s (product p N s a x) b

ipra_subst twoSided

theorem change_belongs (p N s a b x : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b)
    (hx : Γ ⊢[PRAAx] belongs p N s x) : Γ ⊢[PRAAx] belongs p N s (twoSided p N s a b x) :=
  product_belongs _ _ _ _ _ f (product_belongs _ _ _ _ _ f ha hx) hb

theorem change_congr (p N s : PTm n) {a b x c d y : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ c) (hb : Γ ⊢[PRAAx] b ≐ d) (hx : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] twoSided p N s a b x ≐ twoSided p N s c d y :=
  product_congr _ _ _ (product_congr _ _ _ ha hx) hb

theorem combine (p N s a b c d x : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] twoSided p N s a b (twoSided p N s c d x) ≐
      twoSided p N s (product p N s a c) (product p N s d b) x := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  refine (product_congr _ _ _ (product_assoc p N s a (product p N s c x) d hp hn).eqSymm
    (.eqRefl b)).eqTrans ?_
  exact (product_assoc _ _ _ _ _ _ hp hn).eqTrans
    (product_congr _ _ _ (product_assoc _ _ _ _ _ _ hp hn).eqSymm (.eqRefl _))

theorem cancel_pair (p N s a b c d x : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hx : Γ ⊢[PRAAx] belongs p N s x)
    (l : Γ ⊢[PRAAx] product p N s a c ≐ identity p N s)
    (r : Γ ⊢[PRAAx] product p N s d b ≐ identity p N s) :
    Γ ⊢[PRAAx] twoSided p N s a b (twoSided p N s c d x) ≐ x := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  refine (combine _ _ _ _ _ _ _ _ f).eqTrans ((change_congr _ _ _ l r (.eqRefl _)).eqTrans ?_)
  exact (product_congr _ _ _ (left_identity _ _ _ _ hp hn hx.andE₁) (.eqRefl _)).eqTrans
    (right_identity _ _ _ _ hp hn hx.andE₁)

theorem reciprocal_product (p N s a b : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b) :
    Γ ⊢[PRAAx] reciprocal p N s (product p N s a b) ≐
      product p N s (reciprocal p N s b) (reciprocal p N s a) := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  have h := (product_belongs _ _ _ _ _ f ha hb).andE₂
  refine cancel_left _ _ _ _ _ _ hp hn h (reciprocal_lt _ _ _ _ hp hn) (product_lt _ _ _ _ _ hp hn) ?_
  refine (right_inverse _ _ _ _ hp hn h).eqTrans (Prf.eqSymm ?_)
  refine (product_assoc p N s (product p N s a b) (reciprocal p N s b)
    (reciprocal p N s a) hp hn).eqSymm.eqTrans ?_
  have e := (product_assoc p N s a b (reciprocal p N s b) hp hn).eqTrans
    ((product_congr _ _ _ (.eqRefl _) (right_inverse _ _ _ _ hp hn hb.andE₂)).eqTrans
      (right_identity _ _ _ _ hp hn ha.andE₁))
  exact (product_congr _ _ _ e (.eqRefl _)).eqTrans (right_inverse _ _ _ _ hp hn ha.andE₂)

#print axioms combine
#print axioms cancel_pair
#print axioms reciprocal_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
