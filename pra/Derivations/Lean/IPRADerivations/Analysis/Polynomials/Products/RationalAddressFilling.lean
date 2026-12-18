import IPRADerivations.Analysis.Polynomials.Products.RationalAddressBounds
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedChange
import IPRADerivations.Analysis.Polynomials.Products.RationalProductEvaluation

/-! # Apply a rational matrix to addressed polynomial vectors

The address table stores the vectors as rows. Multiply on the
right by the transpose to keep their original coefficient width.
Both local weights and Gaussian evaluations refer to this product. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Analysis.RationalAddressScale

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed_congr)
open RationalGraphColumns (changeTable change_evaluation_transpose subst_changeTable weighted_change_transpose)
open RationalIntegralColumns (weightedTail weightedRow)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (integralRect)
open RationalPolynomialDot (value subst_value)
open RationalPolynomialMatrix (sample sample_at)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L U E Y p a w X N b d x r y : PTm n}

private def body : PTm 3 := read (fstT (var 2)) (cell (sndT (var 2)) (var 0) (var 1))

def vectors (L U X N : PTm n) := table body X N (pairT L U)

def applyRows (E L U X b N d : PTm n) :=
  changeTable (vectors L U X N) (transpose E b N) X N b d

ipra_subst vectors [subst_table]
ipra_subst applyRows [subst_vectors,subst_changeTable,subst_transpose]

theorem vector_at (L U : PTm n) (hx : Γ ⊢[PRAAx] lt x X) (hy : Γ ⊢[PRAAx] lt y N) :
    Γ ⊢[PRAAx] cell (vectors L U X N) x y ≐ read L (cell U x y) := by
  refine (table_lookup body _ _ _ _ _ hx hy).eqTrans ?_
  ipra_eval [body]

theorem weighted_vectors (src : Γ ⊢[PRAAx] tableBounds p a L (succ d) U X N) :
    Γ ⊢[PRAAx] weightedTail p a (vectors L U X N) X zero N d := by
  unfold weightedTail weightedRow
  ipra_enter [hx,hy,_low] with [src] using [subst_vectors,subst_tableBounds,
    subst_cell,RationalWeightedLocal.subst_coefficients]
  ipra_rw [vector_at _ _ hx hy] using [RationalWeightedLocal.subst_coefficients]
  exact tableBounds_at src hx hy

theorem weighted_apply (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] tableBounds p a L (succ d) U X N)
    (he : Γ ⊢[PRAAx] integralRect p (scaleMat w E b N) b N) :
    Γ ⊢[PRAAx] weightedTail p (multiply w a) (applyRows E L U X b N d) X zero b d :=
  weighted_change_transpose hp (weighted_vectors src) he

theorem sample_apply (E L U N d z Y : PTm n)
    (hx : Γ ⊢[PRAAx] lt x X) (hr : Γ ⊢[PRAAx] lt r b)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      cell (Syn.shift Y) (var 0) (Syn.shift x) ≐
        value (read (Syn.shift L) (cell (Syn.shift U) (Syn.shift x) (var 0)))
          (Syn.shift d) (Syn.shift z))) :
    Γ ⊢[PRAAx] cell (sample (applyRows E L U X b N d) d X b z) x r ≐
      cell (rightMap (RationalRowSpanGaussianEmbedding.matrix E b N) Y b N X) r x := by
  refine (sample_at (applyRows E L U X b N d) d z hx hr).eqTrans (Prf.eqTrans ?_
    (right_map_cell (RationalRowSpanGaussianEmbedding.matrix E b N) Y b N X r x hr hx).eqSymm)
  refine change_evaluation_transpose (vectors L U X N) (transpose E b N) X N b d z x r (RationalRowSpanGaussianEmbedding.matrix E b N) Y hx hr ?_
  ipra_enter [hy] with [hx,hr] using [subst_transpose,RationalRowSpanGaussianEmbedding.subst_matrix,subst_vectors,subst_cell,subst_value]
  ipra_scope y sh Δ shifting [E,b,N,L,U]
  exact .andI ((RationalRowSpanGaussianEmbedding.matrix_lookup E' b' N' _ _ hr hy).eqTrans
    (embed_congr (transpose_lookup E' b' N' _ _ hy hr).eqSymm))
    ((h.allOpen.wk.impE hy).eqTrans (RationalPolynomialDot.congr (vector_at L' U' hx hy).eqSymm))

#print axioms weighted_vectors
#print axioms weighted_apply
#print axioms sample_apply

end LeanProofs.IPRA.Analysis.RationalAddressScale
