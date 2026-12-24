import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix

/-! # Integer rows and entry bounds under row selection -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalEmbeddedLength (entries column entries_at subst_entries)
open RationalGaussianEmbedding (subst_embed)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {d z G k L : PTm n}

theorem select_integer (h : Γ ⊢[PRAAx] boundedRange f d z)
    (a : Γ ⊢[PRAAx] integerRect G d k) :
    Γ ⊢[PRAAx] integerRect (selectRows f d z G) d k := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] with [h,a] using [subst_integerRect,subst_boundedRange,
    subst_denominatorOf,subst_cell,subst_selectRows]
  ipra_scope [_,j] _ _ shifting [G,z]
  ipra_rw [select_at f z' G' j hi] using [subst_denominatorOf]
  exact integer_at a (range_at _ _ _ _ h hi) hj

theorem select_entries (h : Γ ⊢[PRAAx] boundedRange f d z)
    (a : Γ ⊢[PRAAx] entries G d k L) :
    Γ ⊢[PRAAx] entries (selectRows f d z G) d k L := by
  unfold entries column
  ipra_enter [hj,hi] with [h,a] using [subst_entries,subst_boundedRange,
    subst_bounded,subst_embed,subst_cell,subst_selectRows]
  ipra_scope [j,_] _ _ shifting [G,z]
  ipra_rw [select_at f z' G' j hi] using [subst_bounded,subst_embed]
  exact entries_at a (range_at _ _ _ _ h hi) hj

#print axioms select_integer
#print axioms select_entries

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
