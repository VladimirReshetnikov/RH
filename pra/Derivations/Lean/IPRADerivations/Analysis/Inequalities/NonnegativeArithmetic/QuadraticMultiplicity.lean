import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.QuadraticProduct
import IPRADerivations.Foundations.HistogramProductBound
import IPRADerivations.Core.ProdLemmas

/-! # A quadratic product with bounded multiplicities

The list need not be sorted. If each q ≥ 2 occurs at most d times,
the product of (1 + 1/q²)^r is bounded by 2^(dr). The table g stores
q−2 and no distinctness test is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.QuadraticProduct

open_ipra
open LeanProofs.IPRA.Foundations.NaturalHistogram (count product_le_of_count_le)
open LeanProofs.IPRA.Foundations.FamilyComposition (mapFamily)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem positive (N x : PTm n) : Γ ⊢[PRAAx] le one (ap2 (prodF denominator) N x) := by
  apply prod_one_le_bounded
  ipra_enter [_hi]
  refine le_congr (.eqRefl _) (denominator_at _ _).eqSymm ?_
  exact Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _)

theorem repeated (g : PTm 2) (N J x y d r : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N)))
    (cap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (count g (Syn.shift J) (Syn.shift y) (var 0)) (Syn.shift d))) :
    Γ ⊢[PRAAx] le (pw (ap2 (prodF (mapFamily numerator g)) J (pairT x y)) r)
      (pw two (d*r) * pw (ap2 (prodF (mapFamily denominator g)) J (pairT x y)) r) := by
  have h := product_le_of_count_le numerator denominator g N J x y d two fit cap
    (.allI (.impI (ordered _ _))) (positive N x) (bound N x)
  exact le_congr (.eqRefl _) ((pw_mul_bases _ _ _).eqTrans
    (congrMul (pw_pow _ _ _) (.eqRefl _))) (pw_le_pw r h)

#print axioms positive
#print axioms repeated

end LeanProofs.IPRA.Analysis.QuadraticProduct
