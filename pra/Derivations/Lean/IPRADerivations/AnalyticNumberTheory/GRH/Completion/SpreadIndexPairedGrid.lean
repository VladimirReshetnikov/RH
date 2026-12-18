import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePolynomialDual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPairedOrbit

/-! # Compute the paired orbit grid from a polynomial left inverse -/

set_option maxHeartbeats 780000
set_option maxRecDepth 34000
set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGramProducer (Rates)
open TerminalLatticeSample (Margins grid pairedBasis pairedCut unitData withUnitEntry unitLoss
  unitHeight unitMesh earlierDenominator preliminary coefficientRank
  computedDual computed_dual frameChecks fieldInput gram_floor_of_earlier
  admissible fixed floor_at_right ranks_of_floor unit_live source_of_field earlier_of_polynomial preliminary_witness)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D C : PTm 1)

private theorem field_eq (a d : TerminalTraceGram.Data 1) (L M r : PTm 1)
    (gen : a.generator = d.generator) (deg : a.degree = d.degree) :
    fieldInput a L r = fieldInput d M r := by
  simp only [fieldInput, TerminalCorrectedGram.Data.fieldTest, TerminalCorrectedGram.Data.F,
    TerminalLatticeSample.fixed, gen, deg]

private theorem has_grid (a : TerminalTraceGram.Data 1) (L r Y : PTm 1)
    (b : Margins) (U : PTm 1) (z : Rates) :
    Γ ⊢[PRAAx] le (grid (pairedBasis a L C r) (pairedCut a L C r Y) r z b)
      (unitMesh a L C r Y b U z) :=
  le_trans (le_add_right _ _) (le_add_right _ _)

theorem paired_grid (r : PTm 1) (er : r = w.selectedRank S t D)
    (z : Rates) (b : Margins) (i : PTm 1)
    (hi : Γ ⊢[PRAAx] lt i w.profile.degree)
    (hn : Γ ⊢[PRAAx] le one w.profile.coordinates)
    (hb : Γ ⊢[PRAAx] le one w.profile.rows)
    (hc : Γ ⊢[PRAAx] le one w.profile.classes)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r w.profile.columns)
    (field : Γ ⊢[PRAAx] fieldInput w.profile w.frame.cut r)
    (fill : Γ ⊢[PRAAx] TerminalGeneratorFilling.filling w.profile.filling
      w.profile.rows w.profile.coordinates b.filling)
    (conj : Γ ⊢[PRAAx] TerminalLatticeSample.Pairing.certified
      w.profile.generator C w.profile.degree i) :
    let O := w.pairedOrbit S t D C
    let Y := w.selectedBasis S t D
    let F := O.twistBasis S t D
    let a := unitData F O.frame.cut
    let L := withUnitEntry F O.frame.cut (O.twistSegment S t D)
    let P := computedDual a L r
    let j := preliminary a L r b.filling P C
    let U := earlierDenominator a L r j i
    let u := unitMesh w.profile w.frame.cut C r Y b U z + j
    let V := unitHeight w.profile w.frame.cut C r Y b U
    (Γ ⊢[PRAAx] coefficientRank a L r) →
    (Γ ⊢[PRAAx] fieldInput a L r) ∧
    (Γ ⊢[PRAAx] le (grid a L r z b) u) ∧
    (Γ ⊢[PRAAx] frameChecks a L r b (unitLoss w.profile b) V u i) := by
  subst r
  intro O Y F a L P j U u V test
  have late : Γ ⊢[PRAAx] le (unitMesh w.profile w.frame.cut C (w.selectedRank S t D) Y b U z) u :=
    le_add_right _ _
  have ha := source_of_field w.profile w.frame.cut _ field
  have hx := w.support_positive S t D orbit rank.andE₁
  have dual := computed_dual a L _ ha.andE₁ test
  have early := earlier_of_polynomial a L _ b.filling P C i ha hb hc hx rank.andE₂ fill hi dual
  have obs := preliminary_witness a L (w.selectedRank S t D) b.filling P C i ha hi conj
  have floor := gram_floor_of_earlier a L _ b.filling u j i ha hb hx rank.andE₂ fill hi
    (le_add_left _ _) early
  have ea : a = _ := paired_data w S t D C
  have eL : L = _ := paired_segment w S t D C
  refine ⟨?_,?_,paired_frame w S t D C z b U i j u hi hn hb orbit rank field fill obs late floor⟩
  · rw [field_eq a w.profile L w.frame.cut _ rfl rfl]
    exact field
  · rw [ea,eL]
    exact le_trans (has_grid C w.profile w.frame.cut _ Y b U z) late

/-- Use the preliminary observations only to certify the exact multiplication
matrix. The later upper estimates can use a different grid. -/
theorem paired_full (r : PTm 1) (er : r = w.selectedRank S t D)
    (z : Rates) (b : Margins) (i : PTm 1)
    (hi : Γ ⊢[PRAAx] lt i w.profile.degree)
    (hn : Γ ⊢[PRAAx] le one w.profile.coordinates)
    (hb : Γ ⊢[PRAAx] le one w.profile.rows)
    (hc : Γ ⊢[PRAAx] le one w.profile.classes)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r w.profile.columns)
    (field : Γ ⊢[PRAAx] fieldInput w.profile w.frame.cut r)
    (fill : Γ ⊢[PRAAx] TerminalGeneratorFilling.filling w.profile.filling
      w.profile.rows w.profile.coordinates b.filling)
    (conj : Γ ⊢[PRAAx] TerminalLatticeSample.Pairing.certified
      w.profile.generator C w.profile.degree i) :
    let O := w.pairedOrbit S t D C
    let F := O.twistBasis S t D
    let a := unitData F O.frame.cut
    let L := withUnitEntry F O.frame.cut (O.twistSegment S t D)
    (Γ ⊢[PRAAx] coefficientRank a L r) →
    (Γ ⊢[PRAAx] admissible a ⋏ (fixed a L r).full r) := by
  intro O F a L test
  have h := w.paired_grid S t D C r er z b i hi hn hb hc orbit rank field fill conj test
  have frame := h.2.2
  unfold frameChecks at frame
  ipra_rcases frame as ⟨label,late,independent,close⟩
  have src := source_of_field a L r h.1
  have hx : Γ ⊢[PRAAx] le one a.support :=
    w.support_positive S t D orbit (er ▸ rank.andE₁)
  have low := floor_at_right a L r b.filling (unitLoss w.profile b) _ _ i src
    hb hx rank.andE₂ fill label late independent close
  have live := unit_live F O.frame.cut (O.twistSegment S t D) r src.andE₁
  exact ranks_of_floor a L r _ _ _ _ _ (.andI h.1 (.andI low live))

#print axioms paired_full
#print axioms paired_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
