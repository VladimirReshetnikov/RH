import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerStabilizer

/-! # Coordinate data for a family of frame transformations

The level, the form and its splitting can depend on the retained
term. The two extension maps convert the original lattice and its
projection into the rational coordinates of the split space. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMetricPairing (GramFamily shiftLift subst_shiftLift)
open RationalLocalInversion (scaleMat subst_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W : GramFamily} {x y N : PTm n}

structure Motion where
  metric : PTm 1
  halfForm : PTm 1
  sourceMap : PTm 1
  targetMap : PTm 1
  constraint : PTm 1
  level : PTm 1
  degree : PTm 1
  dimension : PTm 1
  rows : PTm 1
  width : PTm 1
  referenceWidth : PTm 1
  referenceTop : PTm 1
  referenceMiddle : PTm 1
  upper : PTm 1
  middle : PTm 1
  lower : PTm 1

namespace Motion

def correction (C : Motion) (W : GramFamily) (N x y : PTm n) :=
  expanded W (inst1 C.sourceMap x) (inst1 C.dimension x) N (inst1 C.degree x) x y

def scaled (C : Motion) (N x : PTm n) :=
  scaleMat (natCode (inst1 C.level x)) (inst1 C.lower x) (N*inst1 C.degree x) (inst1 C.width x)

def normalized (C : Motion) (W : GramFamily) (N x y : PTm n) :=
  shiftLift (inst1 C.middle x) (C.correction W N x y) (C.scaled N x) (inst1 C.dimension x)
    (N*inst1 C.degree x) (inst1 C.width x)

def setup (C : Motion) (W : GramFamily) (x : PTm n) :=
  let G := inst1 C.metric x
  let H := inst1 C.halfForm x
  let d := inst1 C.dimension x
  let h := inst1 C.degree x
  let L := inst1 C.sourceMap x
  let s := inst1 C.referenceWidth x
  let w := inst1 W.width x
  let X := extend L (inst1 W.columns x) d (inst1 W.ambient x) w h
  matEq (matAdd (transpose H d d) H d d) G d d ⋏ integerMatrix G d ⋏ integerMatrix H d ⋏
    integerRect L d (inst1 W.ambient x*h) ⋏
    matEq (matMul (dual G (inst1 C.referenceMiddle x) d s) X s d (w*h)) (zeroMat s (w*h)) s (w*h) ⋏
    intertwines W (inst1 C.constraint x) L (inst1 C.targetMap x) d (inst1 C.rows x) h x

def realizes (C : Motion) (W : GramFamily) (N x y : PTm n) :=
  let q := inst1 C.rows x
  let t := inst1 C.width x
  let h := inst1 C.degree x
  let Y := expandedTarget W (inst1 C.targetMap x) q N h x y
  matEq (matMul (inst1 C.constraint x) (inst1 C.middle y) q (inst1 C.dimension x) t)
    (matMul Y (C.scaled N x) q (N*h) t) q t

ipra_subst correction [subst_expanded,subst_inst1]
ipra_subst scaled [subst_scaleMat,subst_natCode,subst_inst1]
ipra_subst normalized [subst_shiftLift,subst_correction,subst_scaled,subst_inst1]
ipra_subst setup [subst_inst1,subst_matEq,subst_matAdd,subst_matMul,subst_dual,subst_transpose,
  subst_integerMatrix,subst_integerRect,subst_extend,subst_zeroMat,subst_intertwines]
ipra_subst realizes [subst_inst1,subst_matEq,subst_matMul,subst_expandedTarget,subst_scaled]

end Motion
end LeanProofs.IPRA.Analysis.RationalSplitColumn
