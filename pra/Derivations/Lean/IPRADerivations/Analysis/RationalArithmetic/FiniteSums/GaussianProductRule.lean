import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.PairedData

/-! # Splitting weighted Gaussian products

If a scalar splits as a sum on the support of a product, one can
distribute it between the two factors and add the resulting sums. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianProductRule

open_ipra
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Combine two finite sums of the same length using a paired parameter. -/
theorem sum_pair_add (t u : PTm 2) (m x y : PTm n) :
    Γ ⊢[PRAAx] qadd (sum t m x) (sum u m y) ≐
      sum (GaussianRationalFiniteSum.addBody (PairedSum.fstB t) (PairedSum.sndB u)) m (pairT x y) :=
  (GaussianInverseBinomialRows.pair_sum_add t u m x y).eqSymm

/-- `(a + c) (p q) = (a p) q + p (c q)`, where the scalar `s` is `a + c` unless `p` or `q` is zero. -/
theorem scalar_leibniz (s a c p q : PTm n)
    (h : Γ ⊢[PRAAx] neg (p ≐ qzero) ⟶ neg (q ≐ qzero) ⟶ s ≐ qadd a c) :
    Γ ⊢[PRAAx] qmul s (qmul p q) ≐ qadd (qmul (qmul a p) q) (qmul p (qmul c q)) := by
  ipra_cases (eq_or_ne p qzero) as [hp0, hpne] with [h]
  · ipra_gauss_eq with [hp0]
  · ipra_cases (eq_or_ne q qzero) as [hq0, hqne] with [h, hpne]
    · ipra_gauss_eq with [hq0]
    · ipra_gauss_eq with [(h.impE hpne).impE hqne]

#print axioms sum_pair_add
#print axioms scalar_leibniz

end LeanProofs.IPRA.Analysis.GaussianProductRule
