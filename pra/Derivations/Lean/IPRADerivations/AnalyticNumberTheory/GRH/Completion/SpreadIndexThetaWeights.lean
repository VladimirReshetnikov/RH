import IPRADerivations.Analysis.Polynomials.Products.RationalAddressBounds
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedDot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleWeights

/-! # Local weights on sampled theta coefficients

Only the original polynomials referenced by the address table need
a bound. Recoding the entries and padding the projection weights
both preserve the same local multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalIntegralColumns (weightedTail weightedRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a L m U h k G : PTm n}

theorem table_bound (_hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (src : Γ ⊢[PRAAx] tableBounds p a L m U h k) :
    Γ ⊢[PRAAx] weightedTail p a (coefficients L m U h k) h zero k (pred m) := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,_hj] with [hm,src] using [subst_tableBounds,subst_coefficients,subst_cell,
    RationalWeightedLocal.subst_coefficients]
  ipra_rw [raw_at _ _ _ _ _ _ _ hi hj,(Common.pos_of_one_le hm).eqSymm]
    using [RationalWeightedLocal.subst_coefficients]
  exact RationalWeightedLocal.normalized_coefficients (tableBounds_at src hi hj)

theorem padded_bound (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (src : Γ ⊢[PRAAx] tableBounds p a L m U G one) :
    Γ ⊢[PRAAx] RationalWeightedDot.column p a (padded L m U G) G (pred m+pred m) zero := by
  unfold RationalWeightedDot.column
  ipra_enter [hi] with [hp,hm,src] using [Fermat.subst_prime,subst_tableBounds,subst_padded,
    subst_cell,RationalWeightedLocal.subst_coefficients]
  ipra_scope i sh Δ shifting [m]
  have width := (congrAdd (.eqRefl (pred m')) (Common.pos_of_one_le hm)).eqTrans (add_succ _ _)
  ipra_rw [padded_at _ _ _ _ _ zero hi (le_refl one),width.eqSymm]
    using [RationalWeightedLocal.subst_coefficients]
  exact RationalWeightedLocal.padded_normalized _ hp (tableBounds_at src hi (le_refl one))

#print axioms table_bound
#print axioms padded_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
