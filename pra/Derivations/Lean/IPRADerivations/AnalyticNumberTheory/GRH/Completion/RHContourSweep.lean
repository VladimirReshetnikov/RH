import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourThreeSides
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSegmentPath

/-! Propagate one coefficient comparison at the physical point 2
to every rational boundary point. All three segment lengths, the
precision needed at the start and the degree conditions are fixed
before choosing a target node or a mesh refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSweep

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open ContourJoinNodeClear (onContour subst_onContour)
open GaussianRationalMetric (bounded)
open RetainedHorizontalContourGeometry (centered subst_centered)
open RHContourChartStep (rows)
open RHContourRowPath (precision)
open RHContourSegment (side scale steps steps_positive node_bound vector_bound)
open RHContourSegmentPath (controls funded line rows_congr)
open RHContourThreeSides (base base_at route turn)
open WeightedContourNode (residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def before (Ru Rt F M L B N T p : PTm n) := precision Ru Rt F M L B N T p zero
ipra_subst before

def startBits (Ru Rt F M L B N T p : PTm n) :=
  let c := before Ru Rt F M L B N T
  c (c (c p))
ipra_subst startBits

def costs (Ru Rt F M L B N T p : PTm n) : Fm PTm n :=
  let c := before Ru Rt F M L B N T
  let pay := funded Ru Rt F M L B N T
  pay (c (c p)) ⋏ pay (c p) ⋏ pay p
ipra_subst costs

/-- The hypotheses do not refer to the chosen refinement. -/
def ready (J S X U H P N K rb κ f r0 Ru Rt F M L B p : PTm n) : Fm PTm n :=
  let T := steps J H F
  le one S ⋏ le X (two*S) ⋏ le one U ⋏ le U (S*H) ⋏ le one F ⋏ le one N ⋏
  (length P ≐ succ N) ⋏ bounded (residue K rb f r0) M one ⋏
  controls J S X U P K rb κ f r0 Ru Rt F L B ⋏ costs Ru Rt F M L B N T p ⋏
  rows P N K rb κ f r0 Ru Rt (base J) (scale F) (startBits Ru Rt F M L B N T p)

ipra_subst ready [base]

theorem boundary (J S X U H P N K rb κ f r0 Ru Rt F M L B p A x j : PTm n)
    (given : Γ ⊢[PRAAx] ready J S X U H P N K rb κ f r0 Ru Rt F M L B p)
    (hA : Γ ⊢[PRAAx] le one A) (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt (centered J x (A*S) j (A*U)) (scale F) p := by
  let T := steps J H F
  let z := fun a b => centered J a (A*S) b (A*U)
  let c := before Ru Rt F M L B N T
  let test := fun a b => rows P N K rb κ f r0 Ru Rt (z a b) (scale F)
  unfold ready at given
  ipra_rcases given as ⟨hS,hX,hU,high,hF,hN,hP,res,all,paid,start⟩
  have hT := steps_positive J H F hF
  have travel (a b a' b' q : PTm n)
      (ha : Γ ⊢[PRAAx] onContour A S X U a b) (hb : Γ ⊢[PRAAx] onContour A S X U a' b')
      (same : Γ ⊢[PRAAx] side A S X U a b a' b')
      (pay : Γ ⊢[PRAAx] funded Ru Rt F M L B N T q)
      (init : Γ ⊢[PRAAx] test a b (c q)) : Γ ⊢[PRAAx] test a' b' q :=
    line J S X U A a b a' b' P N K rb κ f r0 Ru Rt F M L B T q hF hT hS hA ha hb same all pay
      (vector_bound J H F _ _ hF (node_bound J A S X U H a b hA hS hX high ha)
        (node_bound J A S X U H a' b' hA hS hX high hb)) hN hP res init
  ipra_rcases route A S X U x j hA hU on as ⟨origin,r,t,first,second,last⟩
  have init := rows_congr (base_at J A S U hA hS) start
  have right := travel _ _ _ _ (c (c p)) origin r first paid.andE₁ init
  have across := travel _ _ _ _ (c p) r t second paid.andE₂.andE₁ right
  exact travel _ _ _ _ p t on last paid.andE₂.andE₂ across

#print axioms boundary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSweep
