import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearField
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCalibratedAddresses

/-! Install the rational field and its only label before the basis
selection. The reflected frame uses the identity dictionary on the
original list, the two ratios and the stored support coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity identity_lookup subst_identity)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalAddressMap (preservesRange)
open TerminalLatticeSample (comparisonAt fieldInput gramFloor independentAt linearField linear_field
  linear_distances paired_positive reflected_auxiliary_range reflected_primary)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D K U : PTm 1)

def withLinearField : RegularWitness :=
  { w with frame := { w.frame with trace := linearField w.frame.trace, i := zero } }

def linearMap := identity (succ (w.mirrorSize S t D))

def linearFrame := w.withLinearField.withMirror S t D U (w.linearMap S t D)

def linearChecks :=
  let b := (w.linearFrame S t D U).quotedSelection S t D K
  let e := b.frame
  le one e.trace.rows ⋏ le one e.trace.coordinates ⋏
    gramFloor e.trace e.cut (b.selectedRank S t D) e.u zero U

theorem linear_orbit :
    (w.linearFrame S t D U).orbit.orbitData S t D = w.orbit.orbitData S t D := by
  simp only [linearFrame,withLinearField,linearField,withMirror,mirrorSeed,withGramHeight,orbit,
    OrbitWitness.orbitData,OrbitWitness.basicData,OrbitWitness.sourceShape,OrbitWitness.matrixData]

theorem linear_input (L r : PTm 1) :
    Γ ⊢[PRAAx] fieldInput w.withLinearField.orbit.profile L r :=
  linear_field w.orbit.profile L r

theorem linear_addresses
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.originalAddresses S t D) :
    Γ ⊢[PRAAx] (w.linearFrame S t D U).orbit.addressTests S t D := by
  let L := w.frame.cut
  let T := w.mirrorSize S t D
  have ht : Γ ⊢[PRAAx] le (length L) T :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have ok : Γ ⊢[PRAAx] preservesRange L (RationalAddressMap.redirect (pairT T zero) (identity (succ T))) := by
    unfold preservesRange
    ipra_enter [hj] with [ht] using [subst_length,RationalAddressMap.subst_get,
      RationalAddressMap.subst_redirect,subst_identity]
    have hit := Order.lt_succ_of_le (le_trans (le_of_lt hj) ht)
    have read := RationalAddressMap.read_dictionary (W := pairT (Syn.shift T) zero)
      (identity (succ (Syn.shift T))) (lt_congr (.eqRefl _) (congrSucc (fst_pair _ _)).eqSymm hit)
    exact lt_congr (read.eqTrans (identity_lookup _ _ hit)).eqSymm (.eqRefl _) hj
  exact .andI (.andI (reflected_auxiliary_range w.orbit.profile.support ok ranks.andE₂ h.andE₁) h.andE₁)
    (.andI (reflected_primary ok ranks.andE₁ ranks.andE₂ h.andE₂) h.andE₂)

theorem linear_mirror (h : Γ ⊢[PRAAx] w.linearChecks S t D K U) :
    Γ ⊢[PRAAx] w.withLinearField.mirrorChecks S t D K U (w.linearMap S t D) := by
  let z := w.linearFrame S t D U
  let e := (z.quotedSelection S t D K).frame
  have size : Γ ⊢[PRAAx] length e.cut ≐ w.mirrorSize S t D := by
    simpa only [e,z,linearFrame,withLinearField,linearField,withMirror,mirrorSeed,withGramHeight,orbit,
      mirrorSize,OrbitWitness.profile,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,
      OrbitWitness.selectedParam] using z.mirror_size (Γ := Γ) S t D K
  have hr : Γ ⊢[PRAAx] le one (partnerPrecision e) :=
    paired_positive _ _ _ _ (le_trans (Common.one_le_succ _) (le_add_right _ _))
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI (le_refl one)
    (.andI h.andE₂.andE₂ (linear_distances e.trace.generator e.u size hr))))

theorem frame_of_linear
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.linearChecks S t D K U) :
    let b := (w.linearFrame S t D U).quotedSelection S t D K
    let e := b.frame
    Γ ⊢[PRAAx] independentAt e.trace e.cut (b.selectedRank S t D) e.u e.i ⋏
      comparisonAt e.trace e.cut (b.selectedRank S t D) e.margin.filling e.J e.V e.u e.i :=
  w.withLinearField.frame_of_mirror S t D K U (w.linearMap S t D) hq hp ranks
    (w.linear_input _ _) (w.linear_mirror S t D K U h)

#print axioms linear_addresses
#print axioms linear_orbit
#print axioms frame_of_linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
