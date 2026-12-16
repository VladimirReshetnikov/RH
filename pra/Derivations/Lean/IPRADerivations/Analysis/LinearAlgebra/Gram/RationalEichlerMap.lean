import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnUnitary
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerParameters
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerTrace

/-! # Integral Eichler transformations on a rational split space

Write G = Hᵀ + H. With B = M E the three nontrivial upper blocks
are Bᵀ G, −Bᵀ H B and −B. Their common factor M gives the
level even when 2 is not invertible in the coefficient order. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_congr_matEq
  subst_matAdd)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel
  matSub_congr_matEq matMul_sub_right matMul_sub_left transpose_matAdd transpose_matSub
  metricGram subst_metricGram)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B C D E F J K R S U V X Y b p t : PTm n}
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {M : PTm n}

def eichler (G H E M p b : PTm n) :=
  let a := natCode M
  shear (scaleMat a (dual G E b p) p b)
    (scaleMat a (scaleMat a (metricGram H E b p) p p) p p) (scaleMat a E b p) p b

def increment (G H E M p b : PTm n) :=
  delta (dual G E b p) (scaleMat (natCode M) (metricGram H E b p) p p) E p b

def special (W U L M q : PTm n) :=
  integerMatrix L q ⋏
    matEq U (matAdd (identityMat q) (scaleMat (natCode M) L q q) q q) q q ⋏
    rationalEq (determinant U q) scalarOne ⋏ matEq (metricGram W U q q) W q q

ipra_subst eichler [subst_natCode,subst_shear,subst_dual,subst_scaleMat,subst_metricGram]
ipra_subst increment [subst_natCode,subst_delta,subst_dual,subst_scaleMat,subst_metricGram]
ipra_subst special [subst_integerMatrix,subst_matEq,subst_matAdd,subst_identityMat,
  subst_natCode,subst_scaleMat,subst_rationalEq,subst_determinant,subst_scalarOne,subst_metricGram]

theorem eichler_special (M : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matAdd (transpose H b b) H b b) G b b)
    (ig : Γ ⊢[PRAAx] integerMatrix G b) (ih : Γ ⊢[PRAAx] integerMatrix H b)
    (ie : Γ ⊢[PRAAx] integerRect E b p) :
    Γ ⊢[PRAAx] special (metric G p b) (eichler G H E M p b) (increment G H E M p b) M (p+(b+p)) := by
  have l := eichler_level (M := M) ig ih ie
  have c := parameters (E := E) (p := p) (a := natCode M) h
  exact .andI l.andE₁ (.andI l.andE₂ (.andI (det_shear _ _ _ p b)
    (unitary c.andE₁ c.andE₂.andE₁ c.andE₂.andE₂)))

theorem eichler_of_trace (M : PTm n)
    (sym : Γ ⊢[PRAAx] matEq (transpose G b b) G b b)
    (adj : Γ ⊢[PRAAx] matEq (matMul (transpose X b b) G b b b) (matMul G Y b b b) b b)
    (tr : Γ ⊢[PRAAx] matEq (matAdd Y X b b) (identityMat b) b b)
    (ig : Γ ⊢[PRAAx] integerMatrix G b) (ix : Γ ⊢[PRAAx] integerMatrix X b)
    (ie : Γ ⊢[PRAAx] integerRect E b p) :
    let H := matMul G X b b b
    Γ ⊢[PRAAx] special (metric G p b) (eichler G H E M p b) (increment G H E M p b) M (p+(b+p)) := by
  have split := trace_split sym adj tr ig ix
  exact eichler_special M split.andE₂ ig split.andE₁ ie

#print axioms eichler_of_trace

end LeanProofs.IPRA.Analysis.RationalSplitColumn
