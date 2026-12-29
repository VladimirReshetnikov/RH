import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPairedExpansions
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnShearTestRows

/-! # Certifying a list of weighted shear contributions

Each term has its own precision, block matrices, polynomial data
and coefficient row. The two Horner tests replace the need to
supply any row-space witness for its translated radical. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open PackedRectangle (horner subst_horner scalarMatrix subst_scalarMatrix)
open RationalInnerInverse (inRows inRows_mul inRows_of_matEq rows_of_factor subst_inRows)
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)
open RationalProjectedEnergy.Regular (shiftedExpansion)
open RationalTensorPower (tensorSlot subst_tensorSlot tensorSlot_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f B j l k x i a X C : PTm n}

structure ShearFamily where
  term : PTm 2
  width : PTm 2
  translate : PTm 2
  precision : PTm 2
  top : PTm 2
  bottom : PTm 2
  multiplier : PTm 2
  scale : PTm 2
  polynomial : PTm 2
  coefficients : PTm 2
  length : PTm 2
  weight : PTm 2

namespace ShearFamily

variable (s : ShearFamily)

def checkTerm (q d f B j l i x : PTm n) :=
  let m := Tuple.total q d one
  let N := pw m f*B
  let b := inst2 s.width i x
  let t := monus d b
  let g := inst2 s.translate i x
  let P := inst2 s.precision i x
  let W := inst2 s.top i x
  let T := inst2 s.bottom i x
  let h := inst2 s.scale i x
  let D := inst2 s.multiplier i x
  let y := inst2 s.coefficients i x
  let k := inst2 s.length i x
  let R := shearTranslate q d b g P W T h
  le one b ⋏ lt b d ⋏ lt g m ⋏ le two P ⋏ lt T (PackedRectangle.size P t t) ⋏
    horner s.polynomial P b W y k ≐ zero ⋏
    PackedRectangle.mul P t t t D (horner s.polynomial P t T y k) ≐ scalarMatrix P t h ⋏
    matEq (inst2 s.term i x) (matMul (inst2 s.weight i x) (tensorSlot R m f B j) l N N) l N

def checks (q d f B j l k x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ s.checkTerm (Syn.shift q) (Syn.shift d) (Syn.shift f)
    (Syn.shift B) (Syn.shift j) (Syn.shift l) (var 0) (Syn.shift x))

ipra_subst checkTerm [Tuple.subst_total,subst_inst2,subst_ap2,PackedRectangle.subst_size,
  PackedRectangle.subst_mul,subst_horner,subst_scalarMatrix,subst_matEq,subst_matMul,
  subst_tensorSlot,subst_shearTranslate]
ipra_subst checks [Syn.shift_subst,Syn.subst_shift,subst_checkTerm]

theorem checkTerm_rows (hj : Γ ⊢[PRAAx] lt j f) (e : Γ ⊢[PRAAx] s.checkTerm q d f B j l i x) :
    let m := Tuple.total q d one
    let N := pw m f*B
    let b := inst2 s.width i x
    let g := inst2 s.translate i x
    Γ ⊢[PRAAx] le one b ⋏ lt b d ⋏ lt g m ⋏
      inRows (tensorSlot (radicalTranslate q d b g) m f B j) (inst2 s.term i x) N N l := by
  dsimp only [checkTerm] at e
  ipra_rcases e as ⟨lo,up,hg,hP,ht,hw,hs,eq⟩
  refine .andI lo (.andI up (.andI hg (inRows_of_matEq eq ?_)))
  exact inRows_mul _ _ (tensorSlot_rows B hj
    (rows_of_factor (shearTranslate_factor q _ hP ht hw hs)))

theorem contributions (hj : Γ ⊢[PRAAx] lt j f) (h : Γ ⊢[PRAAx] s.checks q d f B j l k x) :
    Γ ⊢[PRAAx] radicalContributions s.term s.width s.translate q d f B j l k x := by
  dsimp only [radicalContributions]
  ipra_enter [hi] with [hj] using [Tuple.subst_total,subst_inst2,subst_radicalTranslate,
    subst_inRows,subst_tensorSlot,subst_ap2]
  exact s.checkTerm_rows hj (h.allOpen.wk.impE hi)

theorem expansion (hj : Γ ⊢[PRAAx] lt j f)
    (h : Γ ⊢[PRAAx] s.checks q d f (Tuple.total p d f) j one k x)
    (e : Γ ⊢[PRAAx] shiftedExpansion s.term q p d f a X C k x) :
    Γ ⊢[PRAAx] radicalExpansion s.term s.width s.translate q p d f a X C j k x :=
  .andI e (s.contributions hj h)

#print axioms checkTerm_rows
#print axioms contributions
#print axioms expansion

end ShearFamily

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
