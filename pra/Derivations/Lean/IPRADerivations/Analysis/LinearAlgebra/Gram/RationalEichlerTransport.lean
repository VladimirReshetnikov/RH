import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerExtension
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramCorrection

/-! # Enlarge a Gram correction by the scalar coordinates

One residue per column suffices. Tensor the computed correction
with an identity and use the coordinate maps on source and target.
The projection need only intertwine these two maps. -/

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
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_vcatMat matMul_zero_right matMul_zero_left
  matAdd_zero_right)
open RationalMatrixTraceAndProjectors (matSub_zero_right)
open RationalLocalInversion (scaleMat_eq_mul_left)
open RationalMetricPairing (shiftLift subst_shiftLift)
open RationalMetricPairing (GramFamily shift_eq)
open RationalMatrixTraceAndProjectors (matSub_self)

variable {L P Q T N x y s r h u q : PTm n} {W : GramFamily}

def expanded (W : GramFamily) (L u N h x y : PTm n) :=
  extend L (W.correction N x y) u (inst1 W.ambient x) N h

def expandedTarget (W : GramFamily) (K q N h x y : PTm n) :=
  extend K (W.target N x y) q (inst1 W.width x) N h

def intertwines (W : GramFamily) (Q L K u q h x : PTm n) :=
  let d := inst1 W.ambient x
  matEq (matMul Q L q u (d*h)) (extend K (W.projection x) q (inst1 W.width x) d h) q (d*h)

ipra_subst expanded [subst_extend,GramFamily.subst_correction,subst_inst1]
ipra_subst expandedTarget [subst_extend,GramFamily.subst_target,subst_inst1]
ipra_subst intertwines [subst_matEq,subst_matMul,subst_extend,GramFamily.subst_projection,subst_inst1]

theorem expanded_lift (recov : Γ ⊢[PRAAx] W.recovered N x y)
    (il : Γ ⊢[PRAAx] integerRect L u (inst1 W.ambient x*h))
    (comm : Γ ⊢[PRAAx] intertwines W Q L K u q h x) :
    let E := expanded W L u N h x y
    let U := expandedTarget W K q N h x x
    let V := expandedTarget W K q N h x y
    Γ ⊢[PRAAx] integerRect E u (N*h) ⋏
      matEq (matMul Q E q u (N*h)) (matSub U V q (N*h)) q (N*h) :=
  .andI (extend_integer h il recov.andE₁) (extend_lift recov.andE₂ comm)

theorem extended_action (G H R : PTm n)
    (recov : Γ ⊢[PRAAx] W.recovered N x y)
    (comm : Γ ⊢[PRAAx] intertwines W Q L K u q h x)
    (left : Γ ⊢[PRAAx] matEq (matMul Q A q u t)
      (matMul (expandedTarget W K q N h x x) (scaleMat (natCode M) J (N*h) t) q (N*h) t) q t)
    (right : Γ ⊢[PRAAx] matEq (matMul Q B q u t)
      (matMul (expandedTarget W K q N h x y) (scaleMat (natCode M) J (N*h) t) q (N*h) t) q t) :
    let p := N*h
    let E := expanded W L u N h x y
    let dim := p+(u+p)
    let R' := top G H E M R A J p u t
    let A' := shiftLift A E (scaleMat (natCode M) J p t) u p t
    Γ ⊢[PRAAx] matEq (matMul (eichler G H E M p u) (stack R A J p u t) dim dim t)
        (stack R' A' J p u t) dim t ⋏
      matEq (matMul Q A' q u t) (matMul Q B q u t) q t :=
  move_lift G H R (extend_lift recov.andE₂ comm) left right

#print axioms expanded_lift
#print axioms extended_action

end LeanProofs.IPRA.Analysis.RationalSplitColumn
