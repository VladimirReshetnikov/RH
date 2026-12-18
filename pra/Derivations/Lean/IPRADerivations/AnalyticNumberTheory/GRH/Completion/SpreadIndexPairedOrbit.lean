import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitFrameChecks

/-! # Reflect the selected packet without changing the orbit

Append the partners of the original list before the shared unit.
The orbit data, selected rank and measured graph do not depend on
the coefficient dictionary. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGramProducer (Rates)
open TerminalLatticeSample (Margins pairedList pairedTrace pairedBasis pairedCut unitData withUnitEntry unitLoss
  unitHeight unitMesh gramFloor frameChecks fieldInput unit_frame)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D C : PTm 1)

def pairedOrbit : OrbitWitness :=
  let a := w.profile
  let p := pairedTrace a w.frame.cut C (w.selectedRank S t D)
  { w with frame := { w.frame with trace := p, cut := pairedList a w.frame.cut C } }

theorem paired_rank :
    (w.pairedOrbit S t D C).selectedRank S t D = w.selectedRank S t D := rfl

theorem paired_columns :
    (w.pairedOrbit S t D C).selectedBasis S t D = w.selectedBasis S t D := rfl

theorem paired_data :
    let O := w.pairedOrbit S t D C
    unitData (O.twistBasis S t D) O.frame.cut =
      pairedBasis w.profile w.frame.cut C (w.selectedRank S t D) := by
  intro O
  unfold O twistBasis
  rw [paired_rank]
  rfl

theorem paired_segment :
    let O := w.pairedOrbit S t D C
    withUnitEntry (O.twistBasis S t D) O.frame.cut (O.twistSegment S t D) =
      pairedCut w.profile w.frame.cut C (w.selectedRank S t D) (w.selectedBasis S t D) := by
  intro O
  unfold O twistBasis twistSegment
  rw [paired_rank, paired_columns]
  rfl

theorem paired_frame (z : Rates) (b : Margins) (U i j u : PTm 1)
    (hi : Γ ⊢[PRAAx] lt i w.profile.degree)
    (hn : Γ ⊢[PRAAx] le one w.profile.coordinates)
    (hb : Γ ⊢[PRAAx] le one w.profile.rows)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (rank : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏
      le (w.selectedRank S t D) w.profile.columns)
    (field : Γ ⊢[PRAAx] fieldInput w.profile w.frame.cut (w.selectedRank S t D))
    (fill : Γ ⊢[PRAAx] TerminalGeneratorFilling.filling w.profile.filling
      w.profile.rows w.profile.coordinates b.filling)
    (conj : Γ ⊢[PRAAx] TerminalLatticeSample.Pairing.witness
      w.profile.generator C w.profile.degree i j) :
    let O := w.pairedOrbit S t D C
    let Y := w.selectedBasis S t D
    let r := w.selectedRank S t D
    let F := O.twistBasis S t D
    let a := unitData F O.frame.cut
    let L := withUnitEntry F O.frame.cut (O.twistSegment S t D)
    let V := unitHeight w.profile w.frame.cut C r Y b U
    (Γ ⊢[PRAAx] le (unitMesh w.profile w.frame.cut C r Y b U z) u) →
    (Γ ⊢[PRAAx] gramFloor a L r u i U) →
    (Γ ⊢[PRAAx] frameChecks a L r b (unitLoss w.profile b) V u i) := by
  intro O Y r F a L V late floor
  have ea : a = pairedBasis w.profile w.frame.cut C r := paired_data w S t D C
  have eL : L = pairedCut w.profile w.frame.cut C r Y := paired_segment w S t D C
  rw [ea, eL] at floor ⊢
  exact unit_frame w.profile w.frame.cut C r Y b U i z j u hi rank.andE₁ rank.andE₂
    (w.support_positive S t D orbit rank.andE₁) hb hn field fill conj late floor

#print axioms paired_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
