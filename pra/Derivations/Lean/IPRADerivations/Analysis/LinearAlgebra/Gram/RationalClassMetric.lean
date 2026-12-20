import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # A rational class sum with reciprocal stabilizer weights

A column of V lists the b coordinates of a vector at each of c classes.
The block for class i is the common form G divided by the order w(i).
Pulling the blocks back along V gives the form on the chosen columns. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalClassMetric

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode
  subst_sequence)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal subst_reciprocal multiply_zero_left subst_positive)
open RationalFullRankSolver (fullColumns gram_of_rank)
open RationalGaussianEmbedding (scalarZero)
open RationalGramDiagonal (positiveWeights)
open RationalKroneckerProduct (matKron subst_matKron matKron_read symmetric_matKron)
open RationalMatrixAlgebra (diagMat subst_diagMat diagMat_diag diagMat_off)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricGram_symmetric)
open RationalPositiveDefiniteEquivalence (positivePivots_diagMat positivePivots_matKron)
open RationalPositiveDefiniteInverse (positive_reciprocal)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalRepresentationOrder (positive_natCode_of_pos)
open private symmetric_diagMat from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

variable {n : ℕ} {Γ : List (Fm PTm n)} {w : PTm 2} {G V c b d x i j u v : PTm n}

def weights (w : PTm 2) (c x : PTm n) := sequence (reciprocal (natCode w)) c x
ipra_subst weights [subst_sequence]

def blocks (w : PTm 2) (G c b x : PTm n) := matKron (diagMat c (weights w c x)) G c c b b
ipra_subst blocks [subst_matKron,subst_diagMat,subst_weights]

def metric (w : PTm 2) (G V c b d x : PTm n) := metricGram (blocks w G c b x) V (c*b) d
ipra_subst metric [subst_metricGram,subst_blocks,PTm.subst_mul]

theorem weight_at (w : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i c) :
    Γ ⊢[PRAAx] entry (weights w c x) i ≐ reciprocal (natCode (inst2 w i x)) := by
  simpa only [weights,inst2,subst_reciprocal,subst_natCode] using
    sequence_decode (reciprocal (natCode w)) (x := x) hi

theorem same_class (w : PTm 2) (G x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i c) (hu : Γ ⊢[PRAAx] lt u b) (hv : Γ ⊢[PRAAx] lt v b) :
    Γ ⊢[PRAAx] cell (blocks w G c b x) (b*i+u) (b*i+v) ≐
      multiply (reciprocal (natCode (inst2 w i x))) (cell G u v) :=
  (matKron_read _ _ _ _ _ _ _ _ _ _ hi hu hi hv).eqTrans (multiply_congr
    ((diagMat_diag _ _ _ _ hi hi (.eqRefl _)).eqTrans (weight_at w x hi)) (.eqRefl _))

theorem off_class (w : PTm 2) (G x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i c) (hj : Γ ⊢[PRAAx] lt j c) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (hu : Γ ⊢[PRAAx] lt u b) (hv : Γ ⊢[PRAAx] lt v b) :
    Γ ⊢[PRAAx] cell (blocks w G c b x) (b*i+u) (b*j+v) ≐ scalarZero :=
  (matKron_read _ _ _ _ _ _ _ _ _ _ hi hu hj hv).eqTrans
    ((multiply_congr (diagMat_off _ _ _ _ hi hj hne) (.eqRefl _)).eqTrans (multiply_zero_left _))

theorem blocks_symmetric (w : PTm 2) (c x : PTm n) (sym : Γ ⊢[PRAAx] symmetric G b) :
    Γ ⊢[PRAAx] symmetric (blocks w G c b x) (c*b) :=
  symmetric_matKron _ _ _ _ (symmetric_diagMat _ _) sym

theorem blocks_positive (orders : Γ ⊢[PRAAx] positiveWeights w c x)
    (sym : Γ ⊢[PRAAx] symmetric G b) (pos : Γ ⊢[PRAAx] positivePivots G b) :
    Γ ⊢[PRAAx] positivePivots (blocks w G c b x) (c*b) := by
  refine positivePivots_matKron _ _ _ _ (symmetric_diagMat _ _) (positivePivots_diagMat _ _ ?_)
    sym pos
  ipra_enter [hi] using [subst_weights]
  ipra_rw [weight_at w (Syn.shift x) hi] using [subst_positive]
  exact positive_reciprocal (positive_natCode_of_pos (orders.allOpen.wk.impE hi))

theorem metric_symmetric (w : PTm 2) (V c d x : PTm n) (sym : Γ ⊢[PRAAx] symmetric G b) :
    Γ ⊢[PRAAx] symmetric (metric w G V c b d x) d :=
  metricGram_symmetric _ _ _ _ (blocks_symmetric w c x sym)

theorem metric_positive (orders : Γ ⊢[PRAAx] positiveWeights w c x)
    (sym : Γ ⊢[PRAAx] symmetric G b) (pos : Γ ⊢[PRAAx] positivePivots G b)
    (rank : Γ ⊢[PRAAx] fullColumns V (c*b) d) :
    Γ ⊢[PRAAx] positivePivots (metric w G V c b d x) d :=
  gram_of_rank _ _ _ _ (blocks_symmetric w c x sym) (blocks_positive orders sym pos) rank

theorem nonsingular (orders : Γ ⊢[PRAAx] positiveWeights w c x)
    (sym : Γ ⊢[PRAAx] symmetric G b) (pos : Γ ⊢[PRAAx] positivePivots G b)
    (rank : Γ ⊢[PRAAx] fullColumns V (c*b) d) :
    Γ ⊢[PRAAx] nonzero (determinant (metric w G V c b d x) d) :=
  symmetric_positive_nonzero _ _ (metric_symmetric w V c d x sym)
    (metric_positive orders sym pos rank)

#print axioms weight_at
#print axioms same_class
#print axioms off_class
#print axioms blocks_symmetric
#print axioms blocks_positive
#print axioms metric_symmetric
#print axioms metric_positive
#print axioms nonsingular

end LeanProofs.IPRA.Analysis.RationalClassMetric
