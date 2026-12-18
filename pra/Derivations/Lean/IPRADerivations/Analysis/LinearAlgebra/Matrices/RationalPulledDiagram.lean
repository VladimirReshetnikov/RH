import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPulledTriangle
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEuclideanDiagram

/-! # A volume diagram for normalized endomorphisms of a common space

H is the initial metric of the chain. Each separate lift may have its
own starting metric B_i. Its comparison matrix is B_i (A_i q S_i).
Only the determinant of that matrix is used in a volume comparison,
so transferring a determinant need not identify the two bases. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalPulledMetric

open_ipra
open RationalArithmetic (multiply subst_multiply)
open RationalChainVolume (Diagram invariant normalizedEntries squares)
open RationalCommutingTriangle (weights)
open RationalDivision (rationalEq_of_eq rationalEq_multiply_congr rationalEq_refl
  rationalEq_trans rationalEq_recode multiply_one_left)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalLiftChainExchange (triangleRegular triangleEq detBody inst2_detBody metricGram_id_basis)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalProductValues (regular)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S A B : PTm 2} {C : PTm 3}
  {d H q : PTm 1} {m x : PTm n}

def comparison (A S B : PTm 2) (d q : PTm 1) :=
  let b := readAt d (var 1 : PTm 2)
  matMul B (scaleMat (multiply A (readAt q (var 1))) S b b) b b b

def diagram (S : PTm 2) (C : PTm 3) (d H : PTm 1) (A B : PTm 2) (q : PTm 1) : Diagram :=
  ⟨triangle S C d H,C,d,A,S,comparison A S B d q,B⟩

theorem comparison_at (A S B : PTm 2) (d q : PTm 1) (i x : PTm n) :
    let b := readAt d x
    inst2 (comparison A S B d q) i x = matMul (inst2 B i x)
      (scaleMat (multiply (inst2 A i x) (readAt q x)) (inst2 S i x) b b) b b b := by
  simp only [comparison,inst2,subst_matMul,subst_scaleMat,subst_multiply,subst_readAt,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem normalized (A S B : PTm 2) (d q : PTm 1) (m x : PTm n) :
    Γ ⊢[PRAAx] normalizedEntries A S (comparison A S B d q) B d (readAt q x) m x := by
  unfold normalizedEntries
  ipra_enter [_hi] using [subst_readAt]
  rw [comparison_at]
  exact matEq_refl _ _ _

theorem square_prices (S : PTm 2) (C : PTm 3) (d H : PTm 1) (m x : PTm n) :
    Γ ⊢[PRAAx] squares (triangle S C d H) C m x := by
  refine .andI (weights _ _) (.andI (weights _ _) ?_)
  unfold triangleEq
  ipra_enter [_hi,_hj]
  simp only [triangle,inst3,subst_multiply,subst_scalarOne]
  exact rationalEq_multiply_congr
    (RationalDivision.rationalEq_symm (rationalEq_trans
      (rationalEq_of_eq (multiply_one_left scalarOne)) (rationalEq_recode scalarOne)))
    (rationalEq_refl _)

theorem invariant_full (S : PTm 2) (C : PTm 3) (d H : PTm 1) (m x : PTm n) :
    Γ ⊢[PRAAx] invariant (triangle S C d H) S d (identityMat (readAt d x)) m x := by
  unfold invariant
  ipra_enter [_hi] using [subst_identityMat,subst_readAt]
  exact matEq_trans (matMul_id_right _ _ _) (matEq_symm (matMul_id_left _ _ _))

theorem tests (s : Γ ⊢[PRAAx] commuting S d m x)
    (h : Γ ⊢[PRAAx] nonzero (determinant (readAt H x) (readAt d x)))
    (a : Γ ⊢[PRAAx] regular A m x) (b : Γ ⊢[PRAAx] regular (detBody B d) m x)
    (c : Γ ⊢[PRAAx] triangleRegular C m x) (r : Γ ⊢[PRAAx] nonzero (readAt q x)) :
    Γ ⊢[PRAAx] (diagram S C d H A B q).tests (readAt d x) (identityMat (readAt d x))
      (readAt q x) m x := by
  have nz := nonzero_of_rationalEq h
    (determinant_congr_matEq _ _ _ (metricGram_id_basis (readAt H x) (readAt d x)))
  exact .andI (.eqRefl _) (.andI (valid C H s) (.andI (invariant_full _ _ _ _ _ _)
    (.andI nz (.andI a (.andI b (.andI (normalized _ _ _ _ _ _ _)
      (.andI (square_prices _ _ _ _ _ _) (.andI c r))))))))

def common (H : PTm 1) := readAt H (var 1 : PTm 2)

theorem common_at (H : PTm 1) (i x : PTm n) :
    inst2 (common H) i x = readAt H x := by
  simp only [common,inst2,subst_readAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem common_regular (m : PTm n)
    (h : Γ ⊢[PRAAx] nonzero (determinant (readAt H x) (readAt d x))) :
    Γ ⊢[PRAAx] regular (detBody (common H) d) m x := by
  unfold regular
  ipra_enter [_hi] with [h] using [subst_readAt,subst_determinant,subst_nonzero]
  rw [inst2_detBody,common_at]
  exact h

#print axioms comparison_at
#print axioms normalized
#print axioms square_prices
#print axioms invariant_full
#print axioms tests
#print axioms common_regular

end LeanProofs.IPRA.Analysis.RationalPulledMetric
