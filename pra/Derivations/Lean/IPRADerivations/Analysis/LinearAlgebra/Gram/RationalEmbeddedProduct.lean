import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedLength

/-! # Transport bounds through rectangular matrix products

Suppose F' A = E F. Estimate the columns of A W in the metric induced
by F' from the entries of E and F W. A local test L on the same image
only requires integrality of L E and F W. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalEmbeddedLength

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalSyntheticBounds (natCode)
open RationalGaussianEmbedding (embed embed_equal subst_embed)
open RationalIndependentColumns (columnCap)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalRowSpanGaussianEmbedding (matrix_lookup subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E X Y i j t b s J H : PTm n}

theorem entries_at (h : Γ ⊢[PRAAx] entries X b s H)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] bounded (embed (cell X i j)) H one := by
  ipra_elim column_at h hj at i with [hi] using [column,subst_cell,subst_embed,subst_bounded]

theorem entries_congr (eq : Γ ⊢[PRAAx] matEq X Y b s)
    (h : Γ ⊢[PRAAx] entries Y b s H) : Γ ⊢[PRAAx] entries X b s H := by
  unfold entries column
  ipra_enter [hj,hi] with [eq,h] using [subst_matEq,subst_entries,subst_cell,subst_embed,subst_bounded]
  exact bound_congr (embed_equal _ _ (matEq_at eq hi hj)).eqSymm (.eqRefl _) (.eqRefl _)
    (entries_at h hi hj)

theorem entries_mul_at (he : Γ ⊢[PRAAx] entries E t b J) (hx : Γ ⊢[PRAAx] entries X b s H)
    (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] bounded (embed (cell (matMul E X t b s) i j)) (b*(J*H)) one := by
  refine bound_congr (matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold scalarDot
  ipra_qsum_bound (J*H) one [hu] with [hi,hj,he,hx] using [subst_scalarData,subst_matrix,subst_entries]
  have l := bound_congr (matrix_lookup _ _ _ _ _ hi hu).eqSymm (.eqRefl _) (.eqRefl _)
    (entries_at he hi hu)
  have r := bound_congr (matrix_lookup _ _ _ _ _ hu hj).eqSymm (.eqRefl _) (.eqRefl _)
    (entries_at hx hu hj)
  exact bound_congr (scalar_body_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (bounded_product_one l r)

theorem entries_mul (he : Γ ⊢[PRAAx] entries E t b J) (hx : Γ ⊢[PRAAx] entries X b s H) :
    Γ ⊢[PRAAx] entries (matMul E X t b s) t s (b*(J*H)) := by
  unfold entries column
  ipra_enter [hj,hi] with [he,hx] using [subst_entries,subst_matMul,subst_cell,subst_embed,subst_bounded]
  exact entries_mul_at he hx hi hj

variable {F F' A W L m k ℓ r : PTm n}
variable (eq : Γ ⊢[PRAAx] matEq (matMul F' A t m k) (matMul E F t b k) t k)
include eq

theorem transport (W s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul F' (matMul A W m k s) t m s)
      (matMul E (matMul F W b k s) t b s) t s :=
  matEq_trans (matEq_symm (matMul_assoc F' A W t m k s))
    (matEq_trans (matMul_congr_left W t k s eq) (matMul_assoc E F W t b k s))

theorem entries_transport (he : Γ ⊢[PRAAx] entries E t b J)
    (hx : Γ ⊢[PRAAx] entries (matMul F W b k s) b s H) :
    Γ ⊢[PRAAx] entries (matMul F' (matMul A W m k s) t m s) t s (b*(J*H)) :=
  entries_congr (transport eq W s) (entries_mul he hx)

theorem cap_transport (he : Γ ⊢[PRAAx] entries E t b J)
    (hx : Γ ⊢[PRAAx] entries (matMul F W b k s) b s H) :
    let B := b*(J*H)
    Γ ⊢[PRAAx] columnCap (metricGram (identityMat t) F' t m) (matMul A W m k s) m s
      (natCode (t*(B*B))) :=
  cap (entries_transport eq he hx)

theorem integral_transport (hp : Γ ⊢[PRAAx] prime ℓ)
    (he : Γ ⊢[PRAAx] integralRect ℓ (matMul L E r t b) r b)
    (hx : Γ ⊢[PRAAx] integralRect ℓ (matMul F W b k s) b s) :
    Γ ⊢[PRAAx] integralRect ℓ (matMul (matMul L F' r t m) (matMul A W m k s) r m s) r s := by
  have prod := matEq_trans (matMul_assoc L F' (matMul A W m k s) r t m s)
    (matEq_trans (matMul_congr_right L r t s (transport eq W s))
      (matEq_symm (matMul_assoc L E (matMul F W b k s) r t b s)))
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) prod
    (integralRect_matMul _ _ _ _ _ _ hp he hx)

#print axioms entries_at
#print axioms entries_congr
#print axioms entries_mul_at
#print axioms entries_mul
#print axioms transport
#print axioms entries_transport
#print axioms cap_transport
#print axioms integral_transport

end LeanProofs.IPRA.Analysis.RationalEmbeddedLength
