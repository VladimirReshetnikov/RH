import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenPhaseCutoff
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenCutoff

/-! # Choose which sum to use for the cutoff estimate

Only the cutoff test changes. The two pair estimates and the
incomplete diagonal always refer to the screened pieces. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalCoupled (traceSimilarity)
open RationalMatrixFamilies
open RationalProjectedEnergy.OrbitTests (cutoffBound)
open TraceDiagram (orderAt)

inductive CutoffSource (n : ℕ) where
  | direct
  | partition (tag : PTm 2) (count input : PTm n)
  | phases (family : PhaseFamily) (rows samples dimension halfPeriod : PTm n)

namespace CutoffSource

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X F A R U L : PTm 2} {c : Cut 2}
variable {M B m g t f y level N E a C P D q b r G H Y d v Z x k I : PTm n}

def checks (choice : CutoffSource n) (c : Cut 2) (X F A U L : PTm 2)
    (M B m g t f y N E a C G H Y d v Z x k I : PTm n) :=
  let u := source N m g t f E C y
  match choice with
  | .direct =>
    let pieces := byOutput (labels c X A) (screened X F)
    cutoffBound U pieces L G H Y M d m (succ B) v (groupData B m (pairT B u) u) Z x k I
  | .partition tag K z =>
    partitions X F A tag M B m g t f y N E a C K z ⋏
    cutoffBound U F L G H Y M d m B v u Z x k I
  | .phases S K J w h =>
    S.checks X F A M B K J w h m g t f y N E a C ⋏
    cutoffBound U F L G H Y M d m B v u Z x k I

theorem cutoff (choice : CutoffSource n)
    (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y level N E a C)
    (h : Γ ⊢[PRAAx] choice.checks c X F A U L M B m g t f y N E a C G H Y d v Z x k I) :
    let u := source N m g t f E C y
    let pieces := byOutput (labels c X A) (screened X F)
    Γ ⊢[PRAAx] cutoffBound U pieces L G H Y M d m (succ B) v
      (groupData B m (pairT B u) u) Z x k I := by
  cases choice with
  | direct => exact h
  | partition _ _ _ => exact cutoff_of_partitions c ord sim hn data h.andE₁ h.andE₂
  | phases _ _ _ _ _ => exact PhaseFamily.cutoff_of_phases c ord sim hn h.andE₁ h.andE₂

#print axioms cutoff

end CutoffSource
end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
