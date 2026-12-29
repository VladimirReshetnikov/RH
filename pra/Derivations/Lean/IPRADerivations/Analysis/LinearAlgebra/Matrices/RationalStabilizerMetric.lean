import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # The metric weighted by inverse stabilizer sizes

For forward and return multiplicities b and a at opposite entries,
a sⱼ = b sᵢ gives a / sᵢ = b / sⱼ. This is the entrywise adjoint
identity for the diagonal metric with weights 1 / sᵢ. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry subst_sequence)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply recode)
open RationalDivision (reciprocal subst_reciprocal positive_nonzero subst_positive
  multiply_reciprocal_left multiply_reciprocal_right multiply_one_left multiply_one_right
  multiply_recode_left multiply_recode_right rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalGramDiagonal (positiveWeights subst_positiveWeights)
open RationalOrderLaws (positive_congr positive_reciprocal)
open RationalPositiveDefiniteEquivalence (symmetric_diagMat positivePivots_diagMat)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalSignedInteger (natCode subst_natCode natCode_congr natCode_multiply)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s : PTm 2} {m i j x T U a b : PTm n}

def stabilizersPositive (s : PTm 2) (m x : PTm n) := positiveWeights s m x

def stabilizerWeights (s : PTm 2) (m x : PTm n) := sequence (reciprocal (natCode s)) m x

def stabilizerMetric (s : PTm 2) (m x : PTm n) := diagMat m (stabilizerWeights s m x)

ipra_subst stabilizersPositive [subst_positiveWeights]
ipra_subst stabilizerWeights [subst_sequence]
ipra_subst stabilizerMetric [subst_diagMat,subst_stabilizerWeights]

theorem stabilizersPositive_at (pos : Γ ⊢[PRAAx] stabilizersPositive s m x) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le one (inst2 s i x) := by
  ipra_elim pos at i with [hi] using [stabilizersPositive,positiveWeights,subst_inst2]

theorem stabilizerWeights_at (s : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (stabilizerWeights s m x) i ≐ reciprocal (natCode (inst2 s i x)) := by
  simpa only [stabilizerWeights,inst2,subst_reciprocal,subst_natCode] using
    sequence_decode (reciprocal (natCode s)) (x := x) hi

theorem stabilizerMetric_diag (s : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (stabilizerMetric s m x) i i ≐ reciprocal (natCode (inst2 s i x)) :=
  (diagMat_diag _ _ _ _ hi hi (.eqRefl _)).eqTrans (stabilizerWeights_at s x hi)

theorem stabilizerMetric_symmetric (s : PTm 2) (m x : PTm n) :
    Γ ⊢[PRAAx] symmetric (stabilizerMetric s m x) m :=
  symmetric_diagMat _ _

theorem stabilizerMetric_pivots (pos : Γ ⊢[PRAAx] stabilizersPositive s m x) :
    Γ ⊢[PRAAx] positivePivots (stabilizerMetric s m x) m := by
  refine positivePivots_diagMat _ _ ?_
  ipra_enter [hi] with [pos] using [subst_stabilizersPositive,subst_stabilizerWeights,subst_entry,subst_positive]
  exact positive_congr (stabilizerWeights_at _ _ hi).eqSymm
    (positive_reciprocal (positive_natCode_of_pos (stabilizersPositive_at pos hi)))

private theorem reciprocal_balance {u v : PTm n}
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (eq : Γ ⊢[PRAAx] a*v ≐ b*u) :
    Γ ⊢[PRAAx] multiply (reciprocal (natCode u)) (natCode a) ≐
      multiply (natCode b) (reciprocal (natCode v)) := by
  have cross := (natCode_multiply a v).eqTrans
    ((natCode_congr eq).eqTrans ((natCode_multiply b u).eqSymm.eqTrans (multiply_commutative _ _)))
  have right : Γ ⊢[PRAAx] multiply (multiply (natCode a) (natCode v)) (reciprocal (natCode v)) ≐
      recode (natCode a) :=
    ipra_chain [multiply_associative _ _ _, multiply_congr (.eqRefl _)
      (multiply_reciprocal_right _ (positive_nonzero (positive_natCode_of_pos hv))), multiply_one_right _]
  have left : Γ ⊢[PRAAx] multiply (reciprocal (natCode u)) (multiply (natCode a) (natCode v)) ≐
      recode (natCode b) :=
    ipra_chain [multiply_congr (.eqRefl _) cross, ← multiply_associative _ _ _,
      multiply_congr (multiply_reciprocal_left _ (positive_nonzero (positive_natCode_of_pos hu)))
        (.eqRefl _), multiply_one_left _]
  exact ipra_chain [← multiply_recode_right _ _, multiply_congr (.eqRefl _) right.eqSymm,
    ← multiply_associative _ _ _, multiply_congr left (.eqRefl _), multiply_recode_left _ _]

theorem stabilizer_balance_cell (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (pos : Γ ⊢[PRAAx] stabilizersPositive s m x)
    (ha : Γ ⊢[PRAAx] cell U i j ≐ natCode a) (hb : Γ ⊢[PRAAx] cell T j i ≐ natCode b)
    (eq : Γ ⊢[PRAAx] a * inst2 s j x ≐ b * inst2 s i x) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (stabilizerMetric s m x) U m m m) i j)
      (cell (matMul (transpose T m m) (stabilizerMetric s m x) m m m) i j) := by
  refine rationalEq_trans (matMul_diag_left _ _ _ _ _ _ hi hj)
    (rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_symm (matMul_diag_right _ _ _ _ _ _ hi hj)))
  exact ipra_chain [multiply_congr (stabilizerWeights_at s x hi) ha,
    reciprocal_balance (stabilizersPositive_at pos hi) (stabilizersPositive_at pos hj) eq,
    ← multiply_congr ((transpose_lookup T m m i j hi hj).eqTrans hb) (stabilizerWeights_at s x hj)]

#print axioms stabilizersPositive_at
#print axioms stabilizerWeights_at
#print axioms stabilizerMetric_diag
#print axioms stabilizerMetric_symmetric
#print axioms stabilizerMetric_pivots
#print axioms stabilizer_balance_cell

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
