import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueFactor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpaceSums

/-! # Finite sums of residue factors at a fixed tensor slot

The data for each summand may vary with its index. All factors
use the same radical test at the chosen slot, so inclusion of
the rows of their sum follows from the separate validity checks. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalInnerInverse (inRows subst_inRows eachInRows inRows_matSum_rect inRows_of_matEq)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalTensorPower (tensorSlot subst_tensorSlot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2} {p m f B j l k x D : PTm n}

def residueSumData (p m f B j l x : PTm n) :=
  pairT (pairT (pairT p m) (pairT f B)) (pairT (pairT j l) x)

ipra_subst residueSumData

def residueTerms (F V H : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  residueFactor F V (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (fstT b)) (sndT (fstT b)) (inst2 H (var 0) (sndT b))

theorem residueTerms_at (F V H : PTm 2) (p m f B j l x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (residueTerms F V H) i (residueSumData p m f B j l x) ≐
      residueFactor F V p m f B j l (inst2 H i x) := by
  ipra_eval! [residueTerms,residueSumData,subst_residueFactor,subst_inst2]

def residueExpansion (F V H : PTm 2) (p m f B j l k x D : PTm n) :=
  let N := pw (Tuple.total p m one) f*B
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    residueValid F V (Syn.shift p) (Syn.shift m) (inst2 H (var 0) (Syn.shift x))) ⋏
  matEq D (matSum (residueTerms F V H) k (residueSumData p m f B j l x) N) l N

ipra_subst residueExpansion [Syn.shift_subst,Syn.subst_shift,subst_residueValid,subst_inst2,
  subst_matEq,subst_matSum,subst_residueSumData,Tuple.subst_total,subst_ap2]

theorem residueExpansion_rows (hj : Γ ⊢[PRAAx] lt j f) (hf : Γ ⊢[PRAAx] field p m)
    (hl : Γ ⊢[PRAAx] le l (pw (Tuple.total p m one) f*B))
    (h : Γ ⊢[PRAAx] residueExpansion F V H p m f B j l k x D) :
    let M := Tuple.total p m one
    let N := pw M f*B
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram p m) M f B j) D N N l := by
  dsimp only [residueExpansion] at h
  refine inRows_of_matEq h.andE₂ (inRows_matSum_rect hl (le_refl _) ?_)
  unfold eachInRows
  ipra_enter [hi] with [hj,hf] using [subst_field,subst_inRows,subst_tensorSlot,subst_radicalGram,
    Tuple.subst_total,subst_ap2,subst_inst2,subst_residueSumData]
  ipra_rw [residueTerms_at] using [subst_inRows]
  exact residueFactor_rows _ _ hj hf (h.andE₁.allOpen.wk.impE hi)

#print axioms residueTerms_at
#print axioms residueExpansion_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
