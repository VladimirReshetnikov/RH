import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSplitSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnScalarApproximation

/-! # Row membership from the scalar sum over a split family

The list of matrix records is constructed internally. The remaining
trace comparison is a scalar error bound at the original scale,
uniform over the tested residues. The depth bound needed to cover
the family is independent of this algebraic implication. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 25500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (splitIntegrals pieceLimit subst_pieceLimit centralUnits pieceModulus signatureWeight)
open GaussianRationalMetric (bounded subst_bounded)
open RationalDivision (subtract subst_subtract)
open RationalGaussianEmbedding (embed subst_embed)
open RationalInnerInverse (inRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F D G B : PTm 2}
  {q p d f l s X Y j r t a L x u C T : PTm n}

def splitTraceError (F D G B : PTm 2) (q p d f l s X Y j r t a L x u C T : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    bounded (embed (subtract
      (fixedTrace (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift l)
        (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (Syn.shift r) (Syn.shift t) (var 0))
      (splitSum F D G B (Syn.shift q) (Syn.shift a) (Syn.shift d) (Syn.shift L) (Syn.shift x)
        (Syn.shift u) (Syn.shift C) (tupleDual (Syn.shift q) (Syn.shift d) (var 0))))) one (Syn.shift T))

ipra_subst splitTraceError [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_bounded,
  subst_embed,subst_subtract,subst_fixedTrace,subst_splitSum,subst_tupleDual]

theorem splitTraceError.mass (hf : Γ ⊢[PRAAx] field q d)
    (e : Γ ⊢[PRAAx] splitTraceError F D G B q p d f l s X Y j r t a L x u C T) :
    Γ ⊢[PRAAx] massTraceError F (unitDensity (signatureWeight D)) (splitTerms G B) q p d f l s X Y j r t
      (L * pieceLimit q a d) (splitArgs q a d L x u C) T := by
  unfold massTraceError
  ipra_enter [hv] with [hf] using [subst_field,subst_bounded,subst_embed,subst_subtract,
    subst_fixedTrace,subst_massPointSum,subst_tupleDual,subst_pieceLimit,subst_splitArgs]
  ipra_scope v _ _ shifting [q,a,d,L,x,u,C]
  have h := splitTerms_sum F D G B a' L' x' u' C' (tupleDual q' d' v) hf.andE₂.andE₂ hf.andE₂.andE₁
  ipra_rw [h] using [subst_bounded,subst_embed,subst_subtract]
  exact e.allOpen.wk.impE hv

theorem section_rows_of_split (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (h : Γ ⊢[PRAAx] splitIntegrals F G B q a d L x)
    (c : Γ ⊢[PRAAx] centralUnits D (pieceModulus q a) d u)
    (e : Γ ⊢[PRAAx] splitTraceError F D G B q p d f l s X Y j r t a L x u C
      (traceScale q p d f l s X Y j r t)) :
    let M := Tuple.total q d one
    Γ ⊢[PRAAx] inRows (radicalGram q d) (shiftedSection q p d f l s X Y j r t) M M one :=
  section_rows_of_mass hf hp hj hr ht (splitTerms_valid C hf.andE₂.andE₂ hf.andE₂.andE₁ h c)
    (splitTraceError.mass hf e)

#print axioms splitTraceError.mass
#print axioms section_rows_of_split

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
