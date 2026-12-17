import IPRADerivations.Analysis.Polynomials.Products.RationalCompressedChange
import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalTail
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedCompression

/-! # Local weights after compression and a constant basis change

Bound any set of final columns after the change, using the same
bound before compression. The change itself may have denominators.
Only the inner dimension of the product uses the input prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail)
open RationalScalarRows (compressedTable subst_compressedTable weighted_compress)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q F m A B h k l e t r : PTm n}

theorem weighted_compressed_change (d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m (succ d))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p F m)
    (hk : Γ ⊢[PRAAx] le k l)
    (src : Γ ⊢[PRAAx] weightedTail p q (changeTable A B h k r e) h t r e) :
    Γ ⊢[PRAAx] weightedTail p q
      (changeTable (compressedTable F m A h l e d) B h k r d) h t r d := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,ht] with [hp,hm,hd,hf,hk,src] using [subst_prime,subst_weightedTail,subst_cell,
    subst_changeTable,subst_compressedTable,RationalIntegralBuffers.subst_coefficients,
    RationalWeightedLocal.subst_coefficients]
  refine RationalWeightedLocal.of_values ?_ (weighted_compress _ hp hm hf (weighted_at src hi hj ht))
  ipra_enter with [hi,hj,hm,hd,hk] using [subst_value,subst_cell,subst_compressedTable,subst_changeTable]
  exact (change_compression_prefix _ _ _ _ _ hm hd hk hi hj).eqSymm

#print axioms weighted_compressed_change

end LeanProofs.IPRA.Analysis.RationalGraphColumns
