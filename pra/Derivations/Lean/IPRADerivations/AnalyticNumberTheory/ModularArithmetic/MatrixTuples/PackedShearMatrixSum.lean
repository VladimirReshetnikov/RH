import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstantWeight

/-! # Matrix-valued tests with Sylvester multiplicities

Only the counts over valid residue labels are needed. Once those
counts agree with the homogeneous count, every matrix-valued sum
factors by the same number of intertwiners. The polynomial tests
give one way to establish the count identity. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_multiply_one_right)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalGreedySubspaceSelection (matSum)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq)
open RationalMatrixAverages (weighted subst_weighted constantWeights weighted_constant)
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P h m t W T D y k : PTm n} {F : PTm 2}

def shearMatrixSum (A : PTm 2) (q P m t W T h x r : PTm n) :=
  weighted (shearWeight (var 1)) A (size q m t) (shearWeightData q P m t W T h scalarOne) x r

ipra_subst shearMatrixSum [subst_weighted,subst_size,subst_shearWeightData,subst_scalarOne]

def constantShearCounts (q P m t W T h : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift q) (Syn.shift m) (Syn.shift t)) ⟶
    shearCount (Syn.shift q) (Syn.shift P) (Syn.shift m) (Syn.shift t)
      (Syn.shift W) (Syn.shift T) (Syn.shift h) (var 0) ≐
    homCount (Syn.shift P) (Syn.shift m) (Syn.shift t) (Syn.shift W) (Syn.shift T))

ipra_subst constantShearCounts [Syn.shift_subst,Syn.subst_shift,subst_size,subst_shearCount,
  subst_homCount]

theorem constantShearCounts_of_horner (q : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (ht : Γ ⊢[PRAAx] lt T (size P t t)) (hw : Γ ⊢[PRAAx] horner F P m W y k ≐ zero)
    (hs : Γ ⊢[PRAAx] mul P t t t D (horner F P t T y k) ≐ scalarMatrix P t h) :
    Γ ⊢[PRAAx] constantShearCounts q P m t W T h := by
  unfold constantShearCounts
  ipra_enter [_hr] with [hp,ht,hw,hs] using [subst_size,subst_shearCount,subst_homCount,
    subst_horner,subst_mul,subst_scalarMatrix]
  exact shearCount_eq _ _ hp ht hw hs

theorem shearWeights_constant_of_counts (q : PTm n)
    (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h) :
    Γ ⊢[PRAAx] constantWeights (shearWeight (var 1)) (size q m t)
      (shearWeightData q P m t W T h scalarOne) (natCode (homCount P m t W T)) := by
  unfold constantWeights
  ipra_enter [hr] using [subst_rationalEq,subst_inst2,subst_shearWeightData,
    subst_size,subst_scalarOne,subst_homCount,subst_natCode]
  ipra_scope R sh Δ shifting [q,P,m,t,W,T,h]
  have a := shearWeight_at (Γ := Δ) (var 1) q' P' m' t' W' T' h' scalarOne R
  simp only [SumTactics.inst2_var1] at a
  exact rationalEq_trans (rationalEq_of_eq a)
    (rationalEq_trans (rationalEq_multiply_one_right _)
      (rationalEq_of_eq (natCode_congr (hc.allOpen.wk.impE hr))))

theorem shearMatrixSum_eq_of_counts (A : PTm 2) (q x r : PTm n)
    (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h) :
    Γ ⊢[PRAAx] matEq (shearMatrixSum A q P m t W T h x r)
      (scaleMat (natCode (homCount P m t W T)) (matSum A (size q m t) x r) r r) r r :=
  weighted_constant A x r (shearWeights_constant_of_counts q hc)

theorem shearWeights_constant (q : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (ht : Γ ⊢[PRAAx] lt T (size P t t)) (hw : Γ ⊢[PRAAx] horner F P m W y k ≐ zero)
    (hs : Γ ⊢[PRAAx] mul P t t t D (horner F P t T y k) ≐ scalarMatrix P t h) :
    Γ ⊢[PRAAx] constantWeights (shearWeight (var 1)) (size q m t)
      (shearWeightData q P m t W T h scalarOne) (natCode (homCount P m t W T)) :=
  shearWeights_constant_of_counts q (constantShearCounts_of_horner q hp ht hw hs)

theorem shearMatrixSum_eq (A : PTm 2) (q x r : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (ht : Γ ⊢[PRAAx] lt T (size P t t)) (hw : Γ ⊢[PRAAx] horner F P m W y k ≐ zero)
    (hs : Γ ⊢[PRAAx] mul P t t t D (horner F P t T y k) ≐ scalarMatrix P t h) :
    Γ ⊢[PRAAx] matEq (shearMatrixSum A q P m t W T h x r)
      (scaleMat (natCode (homCount P m t W T)) (matSum A (size q m t) x r) r r) r r :=
  shearMatrixSum_eq_of_counts A q x r (constantShearCounts_of_horner q hp ht hw hs)

#print axioms constantShearCounts_of_horner
#print axioms shearWeights_constant_of_counts
#print axioms shearMatrixSum_eq_of_counts
#print axioms shearWeights_constant
#print axioms shearMatrixSum_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
