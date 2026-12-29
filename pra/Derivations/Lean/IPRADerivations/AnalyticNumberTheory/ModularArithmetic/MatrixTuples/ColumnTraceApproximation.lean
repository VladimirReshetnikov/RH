import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFixedTraceError

/-! # One finite tolerance for a section of shifted traces

Choose the tolerance from the original shifted traces and the
radical Gram matrix. The list, the levels of its pieces and the
coefficient denominators may all depend on that choice. -/

set_option autoImplicit false
set_option maxHeartbeats 1490000
set_option maxRecDepth 26800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalInnerInverse (inRows subst_inRows rowScale_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2}
  {q p d f l s X Y j r t N x : PTm n}

def traceScale (q p d f l s X Y j r t : PTm n) :=
  pointScale q d (shiftedSection q p d f l s X Y j r t)

ipra_subst traceScale [subst_pointScale,subst_shiftedSection]

theorem traceScale_pos (q p d f l s X Y j r t : PTm n) :
    Γ ⊢[PRAAx] le one (traceScale q p d f l s X Y j r t) :=
  rowScale_pos _ _ _ _ _

def traceApproximation (F V H : PTm 2) (q p d f l s X Y j r t : PTm n) :=
  Fm.ex (residueList F V H (Syn.shift q) (Syn.shift d) (fstT (var 0)) (sndT (var 0)) ⋏
    fixedTraceError F V H (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift l) (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (Syn.shift r) (Syn.shift t)
      (fstT (var 0)) (sndT (var 0)) (traceScale (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
        (Syn.shift l) (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (Syn.shift r) (Syn.shift t)))

ipra_subst traceApproximation [Syn.shift_subst,Syn.subst_shift,subst_residueList,subst_fixedTraceError,
  subst_fstT,subst_sndT,subst_traceScale]

theorem traceApproximation_intro (v : Γ ⊢[PRAAx] residueList F V H q d N x)
    (h : Γ ⊢[PRAAx] fixedTraceError F V H q p d f l s X Y j r t N x (traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation F V H q p d f l s X Y j r t := by
  unfold traceApproximation
  ipra_witness (pairT N x) using [subst_residueList,subst_fixedTraceError,subst_traceScale,subst_fstT,subst_sndT]
  ipra_rw [fst_pair N x,snd_pair N x] using [subst_residueList,subst_fixedTraceError]
  exact .andI v h

theorem traceApproximation_rows (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (h : Γ ⊢[PRAAx] traceApproximation F V H q p d f l s X Y j r t) :
    let M := Tuple.total q d one
    Γ ⊢[PRAAx] inRows (radicalGram q d) (shiftedSection q p d f l s X Y j r t) M M one := by
  dsimp only
  unfold traceApproximation at h
  ipra_rcases h as ⟨w⟩ with [hf,hp,hj,hr,ht] using [subst_field,subst_inRows,subst_shiftedSection,
    subst_radicalGram,Tuple.subst_total,subst_ap2,PTm.subst_monus]
  exact inRows_of_pointError hf w.andE₁ (fixedTraceError_point hf.andE₁ hp hj hr ht w.andE₂)

#print axioms traceScale_pos
#print axioms traceApproximation_intro
#print axioms traceApproximation_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
