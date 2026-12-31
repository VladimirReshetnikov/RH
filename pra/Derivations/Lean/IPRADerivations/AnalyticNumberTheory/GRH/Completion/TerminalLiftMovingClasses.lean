import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticTraceMetric
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftCertifiedClasses

/-! # Principal class indices for the moving ordinary twist

Use the trace metric of the same order as the ordinary index
calculation. The residue of the twist gives a valid quadratic
certificate for this metric. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 51000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.QBody (unitDual subst_unitDual)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalMetricGraph.TraceOrder (unit_dual)
open RationalQuadratic (certificate certificate_valid)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TerminalNullChoice.Stage (liftRank rowRank frame_rank_caps)
open TerminalRateSelected (certified)
open Totient (phi)

namespace OrdinaryMovingTrace

variable {n : ℕ} {Γ : List (Fm PTm n)}

def metric (d X : PTm n) :=
  let A := atLevel d X
  basisTraceGram A.E A.C (two*fullCount (num 18480) X)

theorem metric_dual (d X : PTm n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    Γ ⊢[PRAAx] unitDual (metric d X) (two*fullCount (num 18480) X) := by
  have v : Γ ⊢[PRAAx] (certificate (coefficient d) d).valid :=
    certificate_valid (coefficient_spec res).andE₁
  exact unit_dual (atLevel d X) _ (OrdinaryTraceExtension.tables_valid _ _ v) (dimension d X)

#print axioms metric_dual

end OrdinaryMovingTrace

namespace TerminalLiftLevel

variable {Γ : List (Fm PTm 1)}

theorem moving_classes (s : Inputs) (X t : PTm 1) (G R A B : QBody) (F mask : PTm 2)
    (w D N U x i r : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) X)
    (cert : Γ ⊢[PRAAx] certified s X t w D)
    (rank : Γ ⊢[PRAAx] le U (two*liftRank X (nearRank X))) :
    Γ ⊢[PRAAx] levelClasses s X t G R A B F mask D N
      (OrdinaryMovingTrace.metric s.twist X) U x i r := by
  refine certified_classes s X t G R A B F mask w D N _ U x i r srcF srcG large cert rank ?_
  have e : Γ ⊢[PRAAx] conductor s.leftModulus X ≐ conductor (num 18480) X :=
    congrMul orig (.eqRefl _)
  ipra_rw [e] using [subst_unitDual,phi]
  exact OrdinaryMovingTrace.metric_dual s.twist X res

/-- Both ordinary chains, including their final stage. -/
theorem moving_frames_closed (s : Inputs) (X t : PTm 1) (G R A B : QBody) (F mask : PTm 2)
    (w D N j x i r : PTm 1) :
    let H := OrdinaryMovingTrace.metric s.twist X
    let check := fun U => levelClasses s X t G R A B F mask D N H U x i r
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (s.leftModulus ≐ num 18480 ⟶ rem s.twist (num 18480) ≐ num 9239 ⟶
        source s.leftModulus s.twist ⟶ source s.rightModulus s.twist ⟶
        le (cutoffWithPrincipal s t) X ⟶ certified s X t w D ⟶ le j (nearRank X) ⟶
        check (liftRank X j) ⋏ check (rowRank X j)) := by
  intro H check
  refine closeUniv 1 ?_
  ipra_enter [orig,res,srcF,srcG,large,cert,hj]
  have cap := frame_rank_caps X j hj
  have sum := Common.add_le_add cap.andE₁ cap.andE₂
  refine .andI
    (moving_classes s X t G R A B F mask w D N _ x i r orig res srcF srcG large cert ?_)
    (moving_classes s X t G R A B F mask w D N _ x i r orig res srcF srcG large cert ?_)
  · exact le_trans (le_add_right _ _) (le_congr (.eqRefl _) (by ipra_ring) sum)
  · exact le_trans (le_add_left _ _) (le_congr (.eqRefl _) (by ipra_ring) sum)

#print axioms moving_classes
#print axioms moving_frames_closed

end TerminalLiftLevel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
