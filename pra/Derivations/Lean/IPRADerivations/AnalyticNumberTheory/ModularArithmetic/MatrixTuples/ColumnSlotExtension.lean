import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotReading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrincipalExtension

/-! # An exact marked trace at every signature depth

Lift the normalized tuple test through the principal average.
The extra directions at the deeper modulus are killed, and
the coarse test is recovered on the copied columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 25800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth kernelWeight)
open RationalProjectedEnergy.Regular (Span)
open RationalTranslatedRank (tupleAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t l X : PTm n}

def slotExtension (q p d f j r t l X a h : PTm n) :=
  principalExtension q d a h (slotTest q p d f j r t l X)

ipra_subst slotExtension [subst_principalExtension,subst_slotTest]

theorem slotExtension.preserves (p f j r t l X a h : PTm n) (hf : Γ ⊢[PRAAx] field q d) :
    let Q := pw q (signatureDepth a d h)
    let N := Tuple.total Q d one
    Γ ⊢[PRAAx] RationalProjectedEnergy.preserves tupleAction (slotExtension q p d f j r t l X a h)
      N N (pairT N (Tuple.args Q d one)) :=
  principalExtension.preserves a h hf.andE₂.andE₂ hf.andE₂.andE₁
    (slotTest.preserves p d f j r t l X hf.andE₁)

theorem slotExtension.exactTrace (a h : PTm n) (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (op : let N := Simultaneous.total q p d f
      Γ ⊢[PRAAx] RationalProjectedEnergy.preserves Span.columnActions X N (l*N) (RationalProjectedEnergy.Regular.data l N (Simultaneous.args q p d f))) :
    let Q := pw q (signatureDepth a d h)
    Γ ⊢[PRAAx] exactSlotTrace residueProgram q p d f j r t a h (kernelWeight q d a h)
      (slotExtension q p d f j r t l X a h) (Tuple.total Q d one) (pairT Q d) l X :=
  slotTest.exactTrace a h hf hp hj hr ht op (slotExtension.preserves p f j r t l X a h hf)
    (principalExtension.read a h _ hf.andE₂.andE₂ hf.andE₂.andE₁)

#print axioms slotExtension.preserves
#print axioms slotExtension.exactTrace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
