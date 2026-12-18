import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingTriangle
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainDiagram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftCompression
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse

/-! # Restricting a commuting triangle to a fixed column space

Compress each LᵀL to the coordinates of E. The initial and final Gram
matrices are those of E and LE, even when E is not orthonormal. It
suffices that the column projector commute with LᵀL. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCommutingTriangle

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode_multiply natCode_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalChainVolume (Diagram invariant normalizedEntries squares)
open RationalCyclicAction (commutes subst_commutes)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_recode
  multiply_one_right)
open RationalFullRankSolver (fullColumns gram_of_rank)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIdentityMetric (sym pivots)
open RationalLiftChainExchange (LiftTriangle LiftTriangleValid metricGram_right_factor
  metricGram_congr_matEq triangleRegular triangleEq inst2_detBody)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalLiftCompression (compressed subst_compressed gram_mul_compressed pairing project)
open RationalLocalInversion (scaleMat scaleMat_one scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricProjector
  subst_metricProjector metricProjector_mul_V metricGram_symmetric)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalPrimeValuationOrder (value_one)
open RationalProductValues (regular)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2} {d E k : PTm 1} {m x : PTm n}

def square (L : PTm 2) (d : PTm 1) := stem L (transposed L d) d

def columnProjector (d E k : PTm n) := metricProjector (identityMat d) E d k

def stable (L : PTm 2) (d : PTm 1) (P m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    commutes (Syn.shift P) (inst2 (square L d) (var 0) (Syn.shift x)) (readAt d (Syn.shift x)))

ipra_subst columnProjector [subst_metricProjector]
ipra_subst stable [Syn.subst_shift,Syn.shift_subst,subst_commutes,subst_inst2,subst_readAt]

def diagram (L : PTm 2) (d E k : PTm 1) : Diagram :=
  let b := readAt d (var 1 : PTm 2)
  let r := readAt k (var 1 : PTm 2)
  let V := readAt E (var 1 : PTm 2)
  let H := identityMat b
  { T := euclidean L d, C := scalarOne, d := k, A := scalarOne
    R := compressed H V (square L d) b r
    G := metricGram H (matMul L V b b r) b r
    B := metricGram H V b r }

theorem square_at (L : PTm 2) (d : PTm 1) (i x : PTm n) :
    let b := readAt d x
    let A := inst2 L i x
    inst2 (square L d) i x = matMul (transpose A b b) A b b b := by
  rw [square,stem_at,transposed_at]

theorem gram_nz {V b r : PTm n} (h : Γ ⊢[PRAAx] fullColumns V b r) :
    Γ ⊢[PRAAx] nonzero (determinant (metricGram (identityMat b) V b r) r) :=
  symmetric_positive_nonzero _ _ (metricGram_symmetric _ _ _ _ (sym b))
    (gram_of_rank _ _ _ _ (sym b) (pivots b) h)

theorem restrict_square {V b r S : PTm n}
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram (identityMat b) V b r) r))
    (h : Γ ⊢[PRAAx] commutes (columnProjector b V r) S b) :
    Γ ⊢[PRAAx] matEq (matMul S V b b r)
      (matMul V (compressed (identityMat b) V S b r) b r r) b r := by
  let P := columnProjector b V r
  refine matEq_symm (matEq_trans (project _ _ _ _ _) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc P S V b b b r))
    (matEq_trans (matMul_congr_left V b b r h)
      (matEq_trans (matMul_assoc S P V b b b r)
        (matMul_congr_right S b b r (metricProjector_mul_V _ _ _ _ nz))))

theorem square_gram (A V b r : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat b) (matMul A V b b r) b r)
      (pairing (identityMat b) V (matMul (transpose A b b) A b b b) b r) r r := by
  let S := matMul (transpose A b b) A b b b
  refine matEq_trans (metricGram_right_factor _ _ _ _ _ _) ?_
  refine matEq_trans (metricGram_congr_matEq
    (matMul_congr_left A b b b (matMul_id_right _ _ _)) (matEq_refl V b r)) ?_
  exact matEq_trans (matMul_assoc (transpose V b r) S V r b b r)
    (matEq_symm (matMul_congr_left _ _ _ _ (matMul_id_right _ _ _)))

theorem normalized_square (A : PTm n) {V b r : PTm n}
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram (identityMat b) V b r) r)) :
    let I := identityMat b
    let S := matMul (transpose A b b) A b b b
    let R := compressed I V S b r
    Γ ⊢[PRAAx] matEq (metricGram I (matMul A V b b r) b r)
      (matMul (metricGram I V b r) (scaleMat (multiply scalarOne scalarOne) R r r) r r r) r r := by
  intro I S R
  have e := (natCode_multiply (Γ := Γ) one one).eqTrans (natCode_congr (one_mul one))
  have u := matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq e) (matEq_refl R r r))
    (scaleMat_one R r r)
  exact matEq_trans (square_gram A V b r) (matEq_symm
    (matEq_trans (matMul_congr_right _ _ _ _ u) (gram_mul_compressed _ nz)))

theorem weights (m x : PTm n) :
    Γ ⊢[PRAAx] triangleRegular scalarOne m x := by
  unfold triangleRegular
  ipra_enter [_hi,_hj]
  simp only [inst3,subst_scalarOne]
  exact (value_one two prime_two).andE₁

theorem square_weights (L : PTm 2) (d : PTm 1) (m x : PTm n) :
    Γ ⊢[PRAAx] squares (euclidean L d) scalarOne m x := by
  refine .andI (weights _ _) (.andI (weights _ _) ?_)
  unfold triangleEq
  ipra_enter [_hi,_hj]
  simp only [euclidean,triangle,inst3,subst_multiply,subst_scalarOne]
  exact rationalEq_symm (rationalEq_trans (rationalEq_of_eq (multiply_one_right _))
    (rationalEq_recode _))

theorem action_at (L : PTm 2) (d E k : PTm 1) (i x : PTm n) :
    inst2 (diagram L d E k).R i x =
      compressed (identityMat (readAt d x)) (readAt E x) (inst2 (square L d) i x)
        (readAt d x) (readAt k x) := by
  simp only [diagram,inst2,subst_compressed,subst_identityMat,subst_readAt,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

theorem initial_at (L : PTm 2) (d E k : PTm 1) (i x : PTm n) :
    inst2 (diagram L d E k).B i x =
      metricGram (identityMat (readAt d x)) (readAt E x) (readAt d x) (readAt k x) := by
  simp only [diagram,inst2,subst_metricGram,subst_identityMat,subst_readAt,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

theorem final_at (L : PTm 2) (d E k : PTm 1) (i x : PTm n) :
    inst2 (diagram L d E k).G i x =
      metricGram (identityMat (readAt d x))
        (matMul (inst2 L i x) (readAt E x) (readAt d x) (readAt d x) (readAt k x))
        (readAt d x) (readAt k x) := by
  simp only [diagram,inst2,subst_metricGram,subst_matMul,subst_identityMat,subst_readAt,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem tests (v : Γ ⊢[PRAAx] LiftTriangleValid (euclidean L d) m x)
    (nz : Γ ⊢[PRAAx] nonzero (determinant
      (metricGram (identityMat (readAt d x)) (readAt E x) (readAt d x) (readAt k x)) (readAt k x)))
    (h : Γ ⊢[PRAAx] stable L d (columnProjector (readAt d x) (readAt E x) (readAt k x)) m x) :
    Γ ⊢[PRAAx] (diagram L d E k).tests (readAt k x) (readAt E x) scalarOne m x := by
  refine .andI (.eqRefl _) (.andI v (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_
    (.andI (square_weights _ _ _ _) (.andI (weights _ _) (value_one two prime_two).andE₁))))))))
  · unfold invariant
    ipra_enter [hi] with [nz] using [subst_readAt,subst_determinant,subst_metricGram,
      subst_identityMat,subst_nonzero]
    rw [action_at]
    have s := h.allOpen.wk.impE hi
    simp only [Syn.shift,subst_columnProjector,subst_readAt] at s
    exact restrict_square nz s
  · simpa only [RationalChainVolume.start,diagram,euclidean,triangle,LiftTriangle.G₀At,
      LiftTriangle.d₀At,identity_at] using nz
  · unfold regular
    ipra_enter [_hi]
    simp only [diagram,inst2,subst_scalarOne]
    exact (value_one two prime_two).andE₁
  · unfold regular Diagram.initial
    ipra_enter [_hi] with [nz] using [subst_readAt,subst_determinant,subst_metricGram,
      subst_identityMat,subst_nonzero]
    rw [inst2_detBody,initial_at]
    exact nz
  · unfold normalizedEntries
    ipra_enter [_hi] with [nz] using [subst_readAt,subst_determinant,subst_metricGram,
      subst_identityMat,subst_nonzero,subst_scalarOne]
    rw [initial_at,final_at,action_at,square_at]
    have u (i y : PTm (n+1)) : inst2 (diagram L d E k).A i y = scalarOne := subst_scalarOne _
    rw [u]
    exact normalized_square _ nz

#print axioms tests
#print axioms gram_nz
#print axioms restrict_square
#print axioms square_gram
#print axioms normalized_square
#print axioms square_weights

end LeanProofs.IPRA.Analysis.RationalCommutingTriangle
