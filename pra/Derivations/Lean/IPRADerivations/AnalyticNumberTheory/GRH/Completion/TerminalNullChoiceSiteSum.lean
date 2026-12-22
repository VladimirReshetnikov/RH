import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ReducedResidueSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicePrimeGain

/-! # Group the gain by the actual unit sites

The unit mask is absorbed by the increasing list of reduced
residues. At each label the class-one and ordinary sums are then
combined under the same bounded sum over exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength subst_binaryLength)
open LeanProofs.IPRA.Foundations.SequenceEvaluation (applyEntry apply_entry_at)
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)
open ReducedResidues (labels label label_bit subst_labels sum_labels)
open Totient (phi)
open PrimeRemainderPlaceWeights (placeWeight subst_placeWeight)
open TerminalOriginalPrimeGain (selected)
open TerminalOriginalPrimeGainSum

variable {k : ℕ} {Γ : List (Fm PTm k)}

def gainInputs (d p q Q places x N b m : PTm k) :=
  pairT (data d p Q places x N b) (pairT q m)

ipra_subst gainInputs

def gainCell : PTm 2 :=
  let z := fstT (var 1)
  let t := fstT z
  let a := fstT t
  let h := fstT (sndT t)
  let u := sndT (sndT t)
  siteGain (fstT a) (sndT a) (var 0) (fstT (sndT z)) (fstT h) (sndT h)
    (fstT (fstT u)) (sndT (fstT u)) (sndT u) (sndT (sndT z)) (sndT (var 1))

theorem gain_cell_at (d p e q Q places x N b m τ : PTm k) :
    Γ ⊢[PRAAx] inst2 gainCell e (pairT (gainInputs d p q Q places x N b m) τ) ≐
      siteGain d p e q Q places x N b m τ := by
  ipra_eval [gainCell,gainInputs,data,subst_siteGain]

def sumAt (N z τ : PTm k) :=
  ap2 (sumF gainCell) (binaryLength N) (pairT z τ)

ipra_subst sumAt [subst_binaryLength]

theorem sum_at (d p q Q places x N b m τ : PTm k) :
    let z := data d p Q places x N b
    let W := placeWeight (selected places τ) x N b
    Γ ⊢[PRAAx] sumAt N (gainInputs d p q Q places x N b m) τ ≐
      classOneMask q τ*localSum N z (x*b) τ + m*localSum N z W τ := by
  dsimp only [sumAt,localSum]
  ipra_sum_lin on (binaryLength N) [_he] using [subst_gainInputs,subst_classOneMask,subst_data,
    subst_selected,subst_placeWeight,subst_placeData,subst_binaryLength]
  ipra_rw [gain_cell_at,power_term_at,power_term_at]

def siteBody : PTm 2 :=
  let y := var 1
  let z := sndT y
  let N := sndT (fstT (sndT (sndT (fstT z))))
  sumAt N z (label (fstT y) (var 0))

def siteParams (d p q Q places x N b m : PTm k) :=
  pairT Q (gainInputs d p q Q places x N b m)

ipra_subst siteParams

theorem site_at (d p q Q places x N b m i : PTm k) :
    Γ ⊢[PRAAx] inst2 siteBody i (siteParams d p q Q places x N b m) ≐
      sumAt N (gainInputs d p q Q places x N b m) (label Q i) := by
  ipra_eval [siteBody,siteParams,gainInputs,data,subst_sumAt,ReducedResidues.subst_label]

private theorem class_sum (d p q Q places x N b : PTm k) :
    let z := pairT (data d p Q places x N b) (pairT q (x*b))
    Γ ⊢[PRAAx] ap2 (sumF (applyEntry aBody)) (phi Q) (pairT (labels Q) z) ≐
      ap2 (sumF aBody) Q z := by
  intro z
  apply sum_labels
  ipra_enter [_hi,off] using [z,subst_data,subst_gcd]
  ipra_rw [a_body_at]
  exact mul_eq_zero_of_left (mul_eq_zero_of_left off)

private theorem all_sum (d p Q places x N b : PTm k) :
    let z := data d p Q places x N b
    Γ ⊢[PRAAx] ap2 (sumF (applyEntry totalBody)) (phi Q) (pairT (labels Q) z) ≐
      ap2 (sumF totalBody) Q z := by
  intro z
  apply sum_labels
  ipra_enter [_hi,off] using [z,subst_data,subst_gcd]
  ipra_rw [total_body_at]
  exact mul_eq_zero_of_left off

private theorem site_split (d p q Q places x N b m i : PTm k) (hi : Γ ⊢[PRAAx] lt i (phi Q)) :
    let z := data d p Q places x N b
    Γ ⊢[PRAAx] inst2 (applyEntry aBody) i (pairT (labels Q) (pairT z (pairT q (x*b)))) +
      m*inst2 (applyEntry totalBody) i (pairT (labels Q) z) ≐
      inst2 siteBody i (siteParams d p q Q places x N b m) := by
  dsimp only
  have unit : Γ ⊢[PRAAx] unitMask Q (label Q i) ≐ one := label_bit Q i hi
  ipra_rw [apply_entry_at,apply_entry_at,a_body_at,total_body_at,site_at,sum_at]
  change Γ ⊢[PRAAx] unitMask Q (label Q i)*_ * _ + m*(unitMask Q (label Q i)*_) ≐ _
  ipra_rw [unit,one_mul,one_mul]

def siteSum (d p q Q places x N b m : PTm k) :=
  ap2 (sumF siteBody) (phi Q) (siteParams d p q Q places x N b m)

/-- No primality or positivity conditions are needed to identify
the two finite sums. -/
theorem gain_sites (d p q Q places x N b r m : PTm k) :
    Γ ⊢[PRAAx] gainNumerator d p q Q places x N b r m ≐ r*siteSum d p q Q places x N b m := by
  dsimp only [gainNumerator,siteSum]
  refine congrMul (.eqRefl r) ?_
  ipra_rw [← class_sum d p q Q places x N b,← all_sum d p Q places x N b]
  ipra_sum_lin on (phi Q) [hi] using [subst_labels,subst_data,subst_siteParams,phi]
  exact site_split _ _ _ _ _ _ _ _ _ _ hi

#print axioms gain_cell_at
#print axioms sum_at
#print axioms site_at
#print axioms gain_sites

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
