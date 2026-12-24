import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-! # Entry bounds for a sum of rectangular matrices -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalEmbeddedLength

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open RationalBlockTriangular (matAdd matAdd_at subst_matAdd)
open RationalGaussianEmbedding (subst_embed embed_congr embed_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k J H : PTm n}

theorem entries_add (a : Γ ⊢[PRAAx] entries A m k J) (b : Γ ⊢[PRAAx] entries B m k H) :
    Γ ⊢[PRAAx] entries (matAdd A B m k) m k (J + H) := by
  unfold entries column
  ipra_enter [hj,hi] with [a,b] using [subst_entries,subst_matAdd,subst_cell,subst_embed,subst_bounded]
  exact bound_congr ((embed_congr (matAdd_at _ _ _ _ _ _ hi hj)).eqTrans
    (embed_add _ _)).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_one (entries_at a hi hj) (entries_at b hi hj))

#print axioms entries_add

end LeanProofs.IPRA.Analysis.RationalEmbeddedLength
