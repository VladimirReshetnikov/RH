import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCatalogueFunding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCatalogueSelector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaScheduledChoice

/-! The scheduled detector fits its proved budget. Given the scheduled
prime supply it selects one candidate with small scores simultaneously
for the whole primitive catalogue. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCatalogueChoice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalNonnegativePowers (fraction_congr)
open GeneratedExponentTables (count)
open TwistChoiceCount (detectorBound meanConst primeBound widthExponent)
open TwistChoiceSelection (candidateBit candidateCount candidate_count_data candidate_guards choose_of_count_gap
  chosen parameters)
open TwistThetaDetectorSchedule (timeCutoff timeRoot)
open TwistThetaDetectorScoreReadback (matrix_marked_total_eq)
open TwistThetaMarkedFirstMoment (firstMoment)
open TwistThetaPrimitiveCatalogueEntries (catalogueData scores)
open TwistThetaPrimitiveCatalogueFunding (catalogue_paid)
open TwistThetaPrimitiveCatalogueSelector
open TwistThetaScheduledChoice (catalogueBudget marked_gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The prime count sufficient to make the detector's bounded search succeed. -/
def supply (q a k h : PTm n) : Fm PTm n :=
  let D := primeBound q k h
  le D (num 4*q*k*(q+widthExponent q k h)*candidateCount D (parameters q a zero))

theorem first_moment_paid (q a k h s p z pᵣ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le two k) :
    let y := parameters q a (selectorData q k h s p z)
    Γ ⊢[PRAAx] rationalLE (firstMoment selector score (primeBound q k h) y y)
      (fraction (catalogueBudget q k h) one) := by
  intro y
  have read := matrix_marked_total_eq (Γ := Γ) selector scores chart (primeBound q k h) (succ (count q)) y
    (catalogueData q k h s p z) (chart_read q a k h s p z)
  have budget := catalogue_paid selector q k h s p z pᵣ a (selectorData q k h s p z) hq hk
  refine rationalLE_congr read (fraction_congr ?_ (.eqRefl one)) budget
  unfold catalogueBudget
  ipra_ring

theorem choose_of_supply (q a k h s p z pᵣ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le two k)
    (primes : Γ ⊢[PRAAx] supply q a k h) :
    let D := primeBound q k h
    let y := parameters q a (selectorData q k h s p z)
    let d := chosen selector D y
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d y ≐ one) ⋏ (inst2 selector d y ≐ zero) := by
  intro D y
  have same := candidate_count_data (Γ := Γ) D q a zero (selectorData q k h s p z)
  have supplyAt : Γ ⊢[PRAAx] le D (num 4*q*k*(q+widthExponent q k h)*candidateCount D y) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) same) primes
  exact choose_of_count_gap selector D y
    (marked_gap score scale q k h a (selectorData q k h s p z) hq (le_trans Common.one_le_two hk)
      (scale_read q a k h s p z) supplyAt (first_moment_paid q a k h s p z pᵣ hq hk))

/-- The same computed prime works for each ordinal of the augmented catalogue. -/
theorem selected_primitive_entry (o q a k h s p z pᵣ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le two k)
    (primes : Γ ⊢[PRAAx] supply q a k h) (ho : Γ ⊢[PRAAx] lt o (succ (count q))) :
    let y := parameters q a (selectorData q k h s p z)
    let d := chosen selector (primeBound q k h) y
    Γ ⊢[PRAAx] rationalLE (inst3 scores (pred d) o (catalogueData q k h s p z))
      (fraction (detectorBound q k h) two) := by
  intro y d
  have accepted := choose_of_supply q a k h s p z pᵣ hq hk primes
  have hp := (candidate_guards d q a (selectorData q k h s p z) accepted.andE₂.andE₁).andE₁
  have address := Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
  have unmarked := (congrInst2 selector address.eqSymm (.eqRefl y)).eqTrans accepted.andE₂.andE₂
  exact unmarked_primitive_entry (pred d) o q a k h s p z hq ho unmarked

#print axioms first_moment_paid
#print axioms choose_of_supply
#print axioms selected_primitive_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCatalogueChoice
