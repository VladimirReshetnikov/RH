import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMassPoints
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTraceApproximation

/-! # Scalar approximation of a fixed trace difference

To enter the trace criterion it suffices to bound the error of a
list of masked scalar sums. The list supplies central functions at
its own levels. No matrix action or commutation witnesses occur
in the scalar approximation hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalMetric (bounded subst_bounded)
open RationalDivision (subtract subst_subtract)
open RationalGaussianEmbedding (embed subst_embed)
open RationalInnerInverse (inRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F c H : PTm 2}
  {q p d f l s X Y j r t N x T : PTm n}

def massTraceError (F c H : PTm 2) (q p d f l s X Y j r t N x T : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    bounded (embed (subtract
      (fixedTrace (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift l)
        (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (Syn.shift r) (Syn.shift t) (var 0))
      (massPointSum F c H (Syn.shift q) (Syn.shift d) (tupleDual (Syn.shift q) (Syn.shift d) (var 0))
        (Syn.shift N) (Syn.shift x)))) one (Syn.shift T))

ipra_subst massTraceError [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_bounded,
  subst_embed,subst_subtract,subst_fixedTrace,subst_massPointSum,subst_tupleDual]

theorem massTraceError_lift (hf : Γ ⊢[PRAAx] field q d)
    (h : Γ ⊢[PRAAx] massList F c H q d N x)
    (u : Γ ⊢[PRAAx] massTraceError F c H q p d f l s X Y j r t N x T) :
    Γ ⊢[PRAAx] fixedTraceError F residueProgram (massEntries c H) q p d f l s X Y j r t N
      (massArgs q d x) T := by
  unfold fixedTraceError
  ipra_enter [hv] with [hf,h] using [subst_field,subst_massList,subst_bounded,subst_embed,
    subst_subtract,subst_fixedTrace,subst_pointSum,subst_tupleDual,subst_massArgs]
  ipra_scope v _ _ shifting [q,d]
  have e := massList_sum (tupleDual q' d' v) hf.andE₂.andE₂ hf.andE₂.andE₁ h
  ipra_rw [e] using [subst_bounded,subst_embed,subst_subtract]
  exact u.allOpen.wk.impE hv

theorem traceApproximation_of_mass (hf : Γ ⊢[PRAAx] field q d)
    (h : Γ ⊢[PRAAx] massList F c H q d N x)
    (u : Γ ⊢[PRAAx] massTraceError F c H q p d f l s X Y j r t N x (traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation F residueProgram (massEntries c H) q p d f l s X Y j r t :=
  traceApproximation_intro (H := massEntries c H) (x := massArgs q d x)
    (massList_residueList hf.andE₂.andE₂ hf.andE₂.andE₁ h) (massTraceError_lift hf h u)

theorem section_rows_of_mass (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (h : Γ ⊢[PRAAx] massList F c H q d N x)
    (u : Γ ⊢[PRAAx] massTraceError F c H q p d f l s X Y j r t N x (traceScale q p d f l s X Y j r t)) :
    let M := Tuple.total q d one
    Γ ⊢[PRAAx] inRows (radicalGram q d) (shiftedSection q p d f l s X Y j r t) M M one :=
  traceApproximation_rows (F := F) (V := residueProgram) (H := massEntries c H) hf hp hj hr ht
    (traceApproximation_of_mass hf h u)

#print axioms massTraceError_lift
#print axioms traceApproximation_of_mass
#print axioms section_rows_of_mass

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
