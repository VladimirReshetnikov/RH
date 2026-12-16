import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramResidueColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnListImage

/-! # Assemble the integral Gram correction matrix -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalCosetCode (Family congruent subst_congruent witness subst_witness)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G X Y U V b p Q : PTm n}
open RationalColumnList (pack subst_pack)
namespace GramFamily

variable {F : GramFamily} {N x y i : PTm n}

def projection (F : GramFamily) (x : PTm n) :=
  let p := inst1 F.width x
  let b := inst1 F.ambient x
  matMul (transpose (inst1 F.columns x) b p) (inst1 F.form x) p b b

def correctionList (F : GramFamily) : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let X := inst1 F.columns x
  representative (inst1 F.form x) X X (inst1 F.ambient x) (inst1 F.width x)
    (inst2 F.points (var 0) x) (inst2 F.points (var 0) y)

def correction (F : GramFamily) (N x y : PTm n) :=
  pack F.correctionList (inst1 F.ambient x) N (pairT x y)

def target (F : GramFamily) (N x y : PTm n) :=
  pack F.points (inst1 F.width x) N y

def recovered (F : GramFamily) (N x y : PTm n) :=
  let p := inst1 F.width x
  let b := inst1 F.ambient x
  let E := F.correction N x y
  integerRect E b N ⋏ matEq (matMul (F.projection x) E p b N)
    (matSub (F.target N x x) (F.target N x y) p N) p N

ipra_subst projection [subst_inst1,subst_matMul,subst_transpose]
ipra_subst correction [subst_inst1,subst_pack]
ipra_subst target [subst_inst1,subst_pack]
ipra_subst recovered [subst_inst1,subst_correction,subst_projection,subst_target,
  subst_matEq,subst_integerRect,subst_matMul,subst_matSub]

theorem computed (F : GramFamily) (i x y : PTm n) :
    let X := inst1 F.columns x
    Γ ⊢[PRAAx] inst2 F.correctionList i (pairT x y) ≐
      representative (inst1 F.form x) X X (inst1 F.ambient x) (inst1 F.width x)
        (inst2 F.points i x) (inst2 F.points i y) := by
  intro X
  unfold X
  rw [inst2]
  simp [correctionList,subst_representative,subst_inst1,subst_inst2]
  ipra_rw [fst_pair x y,snd_pair x y] using [subst_representative,subst_inst1,subst_inst2]

theorem entry (h : Γ ⊢[PRAAx] F.differences N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    let E := inst2 F.correctionList i (pairT x y)
    let b := inst1 F.ambient x
    let p := inst1 F.width x
    Γ ⊢[PRAAx] integerRect E b one ⋏ matEq (matMul (F.projection x) E p b one)
      (matSub (inst2 F.points i x) (inst2 F.points i y) p one) p one := by
  intro E b p
  unfold E
  ipra_rw [computed F i x y] using [subst_matEq,subst_matMul,subst_integerRect]
  have e : Γ ⊢[PRAAx] F.difference i x y := by
    ipra_elim h at i with [hi] using [differences,subst_difference]
  exact e

theorem recover (h : Γ ⊢[PRAAx] F.differences N x y) :
    Γ ⊢[PRAAx] F.recovered N x y := by
  refine .andI (RationalColumnList.integral ?_) (RationalColumnList.image ?_)
  · unfold RationalColumnList.integralList
    ipra_enter [hi] with [h] using [subst_integerRect,subst_inst1,subst_differences]
    exact (entry h hi).andE₁
  · unfold RationalColumnList.solves
    ipra_enter [hi] with [h] using [subst_matEq,subst_matMul,subst_matSub,subst_inst1,
      subst_projection,subst_differences]
    exact (entry h hi).andE₂

#print axioms recover

end GramFamily
end LeanProofs.IPRA.Analysis.RationalMetricPairing
