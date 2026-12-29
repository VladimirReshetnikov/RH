import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueFactor

/-! # Scalar coefficients and matrices from a finite list of pieces

At a single coordinate the last field of a residue record is a
rational coefficient. The other fields determine the deep action,
the piece, and the outside operator. Matrix validity is independent
of the scalar coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 21800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalInnerInverse (inRows subst_inRows eachInRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2} {p m e N x : PTm n}

def residueMatrix (F V : PTm 2) (p m e : PTm n) :=
  let k := fstT e
  let h := fstT (sndT e)
  let r := sndT (sndT e)
  residueSum F V p (fstT (fstT k)) m (sndT (fstT k)) (fstT (sndT k)) (sndT (sndT k))
    (fstT h) (sndT h) (fstT (fstT r)) (sndT (fstT r)) (fstT (sndT r))

def residueList (F V H : PTm 2) (p m N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    residueValid F V (Syn.shift p) (Syn.shift m) (inst2 H (var 0) (Syn.shift x)))

ipra_subst residueMatrix [subst_residueSum,subst_fstT,subst_sndT]
ipra_subst residueList [Syn.shift_subst,Syn.subst_shift,subst_residueValid,subst_inst2]

def residueScalar (H : PTm 2) : PTm 2 :=
  sndT (sndT (sndT (sndT (inst2 H (var 0) (var 1)))))

def residueMatrices (F V H : PTm 2) : PTm 2 :=
  let w := fstT (var 1)
  residueMatrix F V (fstT w) (sndT w) (inst2 H (var 0) (sndT (var 1)))

theorem residueScalar_at (H : PTm 2) (x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (residueScalar H) i x ≐ sndT (sndT (sndT (sndT (inst2 H i x)))) := by
  ipra_eval [residueScalar,subst_sndT,subst_inst2]

theorem residueMatrices_at (F V H : PTm 2) (p m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (residueMatrices F V H) i (pairT (pairT p m) x) ≐
      residueMatrix F V p m (inst2 H i x) := by
  ipra_eval! [residueMatrices,subst_residueMatrix,subst_inst2]

theorem residueMatrix_rows (hf : Γ ⊢[PRAAx] field p m)
    (v : Γ ⊢[PRAAx] residueValid F V p m e) :
    let M := Tuple.total p m one
    Γ ⊢[PRAAx] inRows (radicalGram p m) (residueMatrix F V p m e) M M M :=
  residueSum_rows_of_occupied hf v.andE₁ v.andE₂

theorem residueList_rows (hf : Γ ⊢[PRAAx] field p m) (h : Γ ⊢[PRAAx] residueList F V H p m N x) :
    let M := Tuple.total p m one
    Γ ⊢[PRAAx] eachInRows (residueMatrices F V H) N (pairT (pairT p m) x) (radicalGram p m) M M M := by
  unfold eachInRows
  ipra_enter [hi] with [hf] using [subst_field,subst_inRows,subst_inst2,subst_pairT,subst_radicalGram,
    Tuple.subst_total]
  ipra_rw [residueMatrices_at] using [subst_inRows]
  exact residueMatrix_rows hf (h.allOpen.wk.impE hi)

#print axioms residueScalar_at
#print axioms residueMatrices_at
#print axioms residueMatrix_rows
#print axioms residueList_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
