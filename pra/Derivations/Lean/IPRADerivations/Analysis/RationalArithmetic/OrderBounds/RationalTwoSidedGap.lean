import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # Two additive comparisons with the same error

Use separate upper bounds until after summation to avoid carrying
absolute values inside a finite sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalTwoSidedGap

open_ipra
open RationalArgmin (rationalEq rationalLE reflexive transitive subst_rationalLE)
open RationalArithmetic (add subst_add)
open RationalDivision (rationalEq_refl rationalEq_add_congr rationalEq_add_zero_left)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (rationalLE_of_rationalEq rationalLE_of_rationalEq_right
  rationalLE_of_add_nonneg rationalLE_add_nonneg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b e c d u : PTm n}

def gap (a b e : PTm n) := rationalLE a (add b e) ⋏ rationalLE b (add a e)

ipra_subst gap [subst_rationalLE,subst_add]

theorem transport (ha : Γ ⊢[PRAAx] rationalEq a c) (hb : Γ ⊢[PRAAx] rationalEq b d)
    (he : Γ ⊢[PRAAx] rationalEq e u) (h : Γ ⊢[PRAAx] gap a b e) :
    Γ ⊢[PRAAx] gap c d u :=
  .andI (rationalLE_of_rationalEq ha (rationalEq_add_congr hb he) h.andE₁)
    (rationalLE_of_rationalEq hb (rationalEq_add_congr ha he) h.andE₂)

theorem ordered (he : Γ ⊢[PRAAx] rationalLE scalarZero e)
    (lo : Γ ⊢[PRAAx] rationalLE b a) (hi : Γ ⊢[PRAAx] rationalLE a (add b e)) :
    Γ ⊢[PRAAx] gap a b e :=
  .andI hi (transitive lo (rationalLE_of_add_nonneg he (rationalEq_refl _)))

theorem vanishing (hb : Γ ⊢[PRAAx] rationalLE scalarZero b)
    (hi : Γ ⊢[PRAAx] rationalLE b e) :
    Γ ⊢[PRAAx] gap scalarZero b e := by
  have he := transitive hb hi
  exact .andI (transitive hb (rationalLE_of_add_nonneg he (rationalEq_refl _)))
    (rationalLE_of_rationalEq_right (rationalEq_add_zero_left e).eqSymm hi)

theorem enlarge (h : Γ ⊢[PRAAx] gap a b e) (hu : Γ ⊢[PRAAx] rationalLE e u) :
    Γ ⊢[PRAAx] gap a b u :=
  .andI (transitive h.andE₁ (rationalLE_add_nonneg (reflexive _) hu))
    (transitive h.andE₂ (rationalLE_add_nonneg (reflexive _) hu))

#print axioms transport
#print axioms ordered
#print axioms vanishing
#print axioms enlarge

end LeanProofs.IPRA.Analysis.RationalTwoSidedGap
