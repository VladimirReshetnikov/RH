import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantFamily
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorBasis

/-! # Entry bounds for tensor products of multiplication tables

The cost is the product of the two bounds. A tensor factor whose
structure constants have absolute value at most one costs nothing. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open RationalDeterminantFamily (boundedEntries subst_boundedEntries bounded_at)
open RationalEmbeddedLength (entries column subst_entries entries_at)
open RationalGaussianEmbedding (embed_multiply embed_congr subst_embed)
open RationalKroneckerProduct (matKron subst_matKron matKron_at kron_quo_lt lt_factor_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B E F h k m s J H : PTm n}

namespace RationalEmbeddedLength

theorem entries_kron (ha : Γ ⊢[PRAAx] entries A h k J) (hb : Γ ⊢[PRAAx] entries B m s H) :
    Γ ⊢[PRAAx] entries (matKron A B h k m s) (h*m) (k*s) (J*H) := by
  unfold entries column
  ipra_enter [hj,hi] with [ha,hb] using
    [subst_entries,subst_cell,subst_embed,subst_bounded,subst_matKron]
  have x := entries_at ha (kron_quo_lt hi) (kron_quo_lt hj)
  have y := entries_at hb (div_mod_at (x := var 0) (lt_factor_right hi)).andE₂
    (div_mod_at (x := var 1) (lt_factor_right hj)).andE₂
  refine bound_congr ?_ (.eqRefl _) (.eqRefl _) (bounded_product_one x y)
  exact ((embed_congr (matKron_at _ _ _ _ _ _ _ _ hi hj)).eqTrans (embed_multiply _ _)).eqSymm

#print axioms entries_kron

end RationalEmbeddedLength

namespace RationalMetricGraph

theorem tensor_height (a : Γ ⊢[PRAAx] boundedEntries E h h J)
    (b : Γ ⊢[PRAAx] boundedEntries F k k H) :
    Γ ⊢[PRAAx] boundedEntries (tensorBasis E F h k) (h*k) (h*k) (J*H) := by
  unfold boundedEntries
  ipra_enter [hi] with [a,b] using
    [subst_boundedEntries,subst_tensorBasis,subst_entries,subst_entry]
  ipra_rw [tensorBasis_at _ _ hi] using [subst_entries]
  exact RationalEmbeddedLength.entries_kron (bounded_at a (kron_quo_lt hi))
    (bounded_at b (div_mod_at (lt_factor_right hi)).andE₂)

theorem tensor_height_one (a : Γ ⊢[PRAAx] boundedEntries E h h one)
    (b : Γ ⊢[PRAAx] boundedEntries F k k H) :
    Γ ⊢[PRAAx] boundedEntries (tensorBasis E F h k) (h*k) (h*k) H := by
  have h := tensor_height a b
  ipra_rw [one_mul H] at h using [subst_boundedEntries]
  exact h

#print axioms tensor_height
#print axioms tensor_height_one

end RationalMetricGraph
end LeanProofs.IPRA.Analysis
