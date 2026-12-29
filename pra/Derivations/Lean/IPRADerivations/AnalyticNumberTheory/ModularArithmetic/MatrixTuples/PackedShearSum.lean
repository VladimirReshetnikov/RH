import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearDistribution
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel

/-! # Rational sums weighted by counts of integral shears

Sum over the residue labels, counting every lift by the number of
solutions of its Sylvester equation. The resulting sum is an exact
multiple of the unweighted sum. No division by the common count is
needed for cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (sum subst_sum)
open RationalSignedInteger (natCode subst_natCode natCode_congr)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P h m t W T D y k : PTm n} {F : PTm 2}

def shearWeightData (q P m t W T h x : PTm n) :=
  pairT (pairT (pairT q P) (pairT m t)) (pairT (pairT W T) (pairT h x))

def shearWeight (A : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  let s := shearCount (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT d) (var 0)
  multiply (natCode s) (inst2 A (var 0) (sndT d))

def shearSum (A : PTm 2) (q P m t W T h x : PTm n) :=
  sum (shearWeight A) (size q m t) (shearWeightData q P m t W T h x)

ipra_subst shearWeightData
ipra_subst shearSum [subst_sum,subst_size,subst_shearWeightData]

theorem shearWeight_at (A : PTm 2) (q P m t W T h x R : PTm n) :
    Γ ⊢[PRAAx] inst2 (shearWeight A) R (shearWeightData q P m t W T h x) ≐
      multiply (natCode (shearCount q P m t W T h R)) (inst2 A R x) := by
  ipra_eval! [shearWeight,shearWeightData,subst_multiply,subst_natCode,subst_shearCount,subst_inst2]

theorem shearSum_eq (A : PTm 2) (q x : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (ht : Γ ⊢[PRAAx] lt T (size P t t)) (hw : Γ ⊢[PRAAx] horner F P m W y k ≐ zero)
    (hs : Γ ⊢[PRAAx] mul P t t t D (horner F P t T y k) ≐ scalarMatrix P t h) :
    Γ ⊢[PRAAx] shearSum A q P m t W T h x ≐
      multiply (natCode (homCount P m t W T)) (sum A (size q m t) x) := by
  refine Prf.eqTrans ?_ (sum_homogeneous A _ _ _)
  refine RationalKernel.sum_eq (shearWeight A) (scaledBody A) _ _ _ ?_
  ipra_enter [_hr] with [hp,ht,hw,hs] using [subst_inst2,subst_shearWeightData,subst_size,
    subst_horner,subst_mul,subst_scalarMatrix,subst_homCount,subst_natCode,subst_pairT]
  refine (shearWeight_at A _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact (multiply_congr (natCode_congr (shearCount_eq _ _ hp ht hw hs)) (.eqRefl _)).eqTrans
    (scaled_term A _ _ _).eqSymm

#print axioms shearWeight_at
#print axioms shearSum_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
