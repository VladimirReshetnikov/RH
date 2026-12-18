import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPulledDiagram

/-! # Recover a lift's Gram determinant from its normalized operator

The operator T on the starting space of a single lift can differ from
the operator S used in the chain. Only their determinants have to agree.
An invertible intertwiner is one sufficient criterion for this equality. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalPulledMetric

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalChainVolume (normalized_determinant relativeBody inst2_relativeBody restore_factor)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_refl rationalEq_multiply_congr
  divide_of_product)
open RationalLiftChainExchange (detBody inst2_detBody)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalLocalInversion (scaleMat subst_scaleMat determinant_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T R J k H V b i x : PTm n}
  {A S B : PTm 2} {d q : PTm 1}

theorem determinant_of_intertwiner (nz : Γ ⊢[PRAAx] nonzero (determinant J k))
    (e : Γ ⊢[PRAAx] matEq (matMul T J k k k) (matMul J R k k k) k k) :
    Γ ⊢[PRAAx] rationalEq (determinant T k) (determinant R k) :=
  rationalEq_trans (rationalEq_symm (divide_of_product nz (determinant_matMul T J k)))
    (normalized_determinant nz e)

theorem transfer_det {G B a : PTm n}
    (h : Γ ⊢[PRAAx] matEq G (matMul B (scaleMat a T k k) k k k) k k)
    (e : Γ ⊢[PRAAx] rationalEq (determinant T k) (determinant R k)) :
    Γ ⊢[PRAAx] rationalEq (determinant G k)
      (determinant (matMul B (scaleMat a R k k) k k k) k) := by
  refine rationalEq_trans (determinant_congr_matEq _ _ _ h)
    (rationalEq_trans (determinant_matMul _ _ _) ?_)
  refine rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) ?_)
    (rationalEq_symm (determinant_matMul _ _ _))
  exact rationalEq_trans (determinant_scaleMat _ _ _)
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) e)
      (rationalEq_symm (determinant_scaleMat _ _ _)))

def rawGram (A S B : PTm 2) (d q : PTm 1) (T H V b k i x : PTm n) :=
  k ≐ readAt d x ⋏
    matEq (metricGram H V b k)
      (matMul (inst2 B i x) (scaleMat (multiply (inst2 A i x) (readAt q x)) T k k) k k k) k k ⋏
    rationalEq (determinant T k) (determinant (inst2 S i x) k)

ipra_subst rawGram [subst_readAt,subst_matEq,subst_metricGram,subst_matMul,subst_inst2,
  subst_scaleMat,subst_multiply,subst_rationalEq,subst_determinant]

theorem raw_of_intertwiner
    (size : Γ ⊢[PRAAx] k ≐ readAt d x)
    (h : Γ ⊢[PRAAx] matEq (metricGram H V b k)
      (matMul (inst2 B i x) (scaleMat (multiply (inst2 A i x) (readAt q x)) T k k) k k k) k k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant J k))
    (e : Γ ⊢[PRAAx] matEq (matMul T J k k k) (matMul J (inst2 S i x) k k k) k k) :
    Γ ⊢[PRAAx] rawGram A S B d q T H V b k i x :=
  .andI size (.andI h (determinant_of_intertwiner nz e))

theorem raw_det (h : Γ ⊢[PRAAx] rawGram A S B d q T H V b k i x) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram H V b k) k)
      (determinant (inst2 (comparison A S B d q) i x) (readAt d x)) := by
  rw [comparison_at]
  ipra_rw [← h.andE₁] using [subst_rationalEq,subst_determinant,subst_matMul,subst_scaleMat]
  exact transfer_det h.andE₂.andE₁ h.andE₂.andE₂

theorem raw_factor (nz : Γ ⊢[PRAAx] nonzero (inst2 (detBody B d) i x))
    (h : Γ ⊢[PRAAx] rawGram A S B d q T H V b k i x) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram H V b k) k)
      (multiply (inst2 (relativeBody (comparison A S B d q) B d) i x) (inst2 (detBody B d) i x)) := by
  rw [inst2_relativeBody,inst2_detBody]
  rw [inst2_detBody] at nz
  exact rationalEq_trans (raw_det h) (restore_factor _ nz)

#print axioms determinant_of_intertwiner
#print axioms transfer_det
#print axioms raw_of_intertwiner
#print axioms raw_det
#print axioms raw_factor

end LeanProofs.IPRA.Analysis.RationalPulledMetric
