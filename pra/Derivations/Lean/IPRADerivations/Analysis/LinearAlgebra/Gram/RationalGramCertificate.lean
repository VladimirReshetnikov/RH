import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDiagonal

/-! # A factorization certificate for a rational metric

A metric `H` is given by its own table, for example a trace form. A
certificate is a square rational matrix `L` and natural weights such
that every cell of `H` equals the corresponding cell of `Lᵀ D L`, where
`D` is the diagonal matrix of the weights. The check is a bounded
comparison of rational cells. It gives `H` the frame `L`, so
Hadamard's bound applies to `det(Yᵀ H Y)` with the code of `H`
unchanged and no change of any other matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalGramCertificate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticBounds (natCode)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open RationalArgmin (rationalLE rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalGaussianEmbedding (embed embed_equal embed_eq_iff)
open RationalGramBound (ratio)
open RationalGramDiagonal (positiveWeights certified certified_matrix certified_frame certified_nonzero)
open RationalGramFrame (framed framed_gram_code framed_hadamard framed_bounded)
open RationalPrimeValuation (nonzero nonzero_iff_of_rationalEq)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open RationalScalarPowerGaussianEmbedding (power)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns)
open TerminalRowWeightedGram (weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Row `r` of two tables has equal rational cells. -/
def sameRow (A B m r : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  rationalEq (cell (Syn.shift A) (Syn.shift r) (var 0)) (cell (Syn.shift B) (Syn.shift r) (var 0)))

/-- Two square tables have equal rational cells. -/
def sameCells (A B m : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ sameRow (Syn.shift A) (Syn.shift B) (Syn.shift m) (var 0))

ipra_subst sameRow [Syn.subst_shift, Syn.shift_subst]
ipra_subst sameCells [Syn.subst_shift, Syn.shift_subst]

theorem cell_at (A B m r j : PTm n) (h : Γ ⊢[PRAAx] sameCells A B m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell A r j) (cell B r j) := by
  ipra_elim h at r with [hr] using [sameCells] at j with [hj] using [sameRow]

/-- Equal rational values give identical codes after Gaussian embedding. -/
theorem matrix_of_sameCells {A B m : PTm n} (h : Γ ⊢[PRAAx] sameCells A B m) :
    Γ ⊢[PRAAx] matrix A m m ≐ matrix B m m := by
  ipra_table_ext [hi,hj] with [h] using [subst_matrix, subst_sameCells]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans
    ((embed_equal _ _ (cell_at _ _ _ _ _ h hi hj)).eqTrans (matrix_lookup _ _ _ _ _ hi hj).eqSymm)

/-- Tables with equal rational cells have the same determinant. -/
theorem determinant_congr (A B m : PTm n) (h : Γ ⊢[PRAAx] sameCells A B m) :
    Γ ⊢[PRAAx] embed (determinant A m) ≐ embed (determinant B m) := by
  refine (determinant_embedding A m).eqTrans (Prf.eqTrans ?_ (determinant_embedding B m).eqSymm)
  ipra_rw [matrix_of_sameCells h] using [subst_scalarDet]

theorem factored_matrix (w : PTm 2) (H L m x : PTm n)
    (h : Γ ⊢[PRAAx] sameCells H (certified w L m x) m) :
    Γ ⊢[PRAAx] matrix H m m ≐ weightedGram w (matrix L m m) m m x :=
  (matrix_of_sameCells h).eqTrans (certified_matrix w L m x)

theorem factored_gram_matrix (w : PTm 2) (H L Y m x : PTm n)
    (h : Γ ⊢[PRAAx] sameCells H (certified w L m x) m) :
    Γ ⊢[PRAAx] matrix (gramMatrix H Y m) m m ≐ weightedGram w (framed (matrix L m m) Y m m) m m x :=
  framed_gram_code w (matrix L m m) H Y m m x (factored_matrix w H L m x h)

/-- A certified metric has the frame `L`. -/
theorem factored_frame (w : PTm 2) (H L m x : PTm n)
    (h : Γ ⊢[PRAAx] sameCells H (certified w L m x) m) :
    Γ ⊢[PRAAx] embed (determinant H m) ≐ scalarDet (weightedGram w (matrix L m m) m m x) m :=
  (determinant_congr H _ m h).eqTrans (certified_frame w L m x)

/-- A certified metric with positive weights and nonsingular `L` is nonsingular. -/
theorem factored_nonzero (w : PTm 2) (H L m x : PTm n)
    (h : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x) (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) :
    Γ ⊢[PRAAx] nonzero (determinant H m) :=
  (nonzero_iff_of_rationalEq ((embed_eq_iff _ _).iffMp (determinant_congr H _ m h))).iffMpr
    (certified_nonzero w L m x pos hL)

/-- Hadamard's bound for `det(Yᵀ H Y)` from a factorization certificate
of `H` and caps on the weighted squared norms of the columns of `L Y`. -/
theorem factored_hadamard (w : PTm 2) (H L Y m r x K M : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hr : Γ ⊢[PRAAx] le r m) (hK : Γ ⊢[PRAAx] sign K) (hM : Γ ⊢[PRAAx] sign M)
    (short : Γ ⊢[PRAAx] shortColumns w (framed (matrix L m m) Y m m) m r x K)
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed (matrix L m m) Y m m) m m r x M) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m)
        (multiply (power K r) (power M (monus m r))) :=
  framed_hadamard w (matrix L m m) H Y m m r x K M hm (factored_frame w H L m x h) hr hK hM
    short aux

/-- The same bound as one natural fraction. -/
theorem factored_bounded (w : PTm 2) (H L Y m r x a b c e : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hr : Γ ⊢[PRAAx] le r m) (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le one e)
    (short : Γ ⊢[PRAAx] shortColumns w (framed (matrix L m m) Y m m) m r x (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed (matrix L m m) Y m m) m m r x (ratio c e)) :
    Γ ⊢[PRAAx] bounded (embed (determinant (gramMatrix H Y m) m))
      (pw a r*pw c (monus m r)) (pw b r*pw e (monus m r)) :=
  framed_bounded w (matrix L m m) H Y m m r x a b c e hm (factored_frame w H L m x h) hr hb he
    short aux

#print axioms matrix_of_sameCells
#print axioms factored_matrix
#print axioms factored_gram_matrix
#print axioms determinant_congr
#print axioms factored_frame
#print axioms factored_nonzero
#print axioms factored_hadamard
#print axioms factored_bounded

end LeanProofs.IPRA.Analysis.RationalGramCertificate
