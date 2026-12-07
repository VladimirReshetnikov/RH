import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendSelectedOriginalPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.DyadicPolynomialBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleSeparation

/-! Attach the computed original place list to the cofinal source
configuration, using the field exponent at the actual near rank. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalPlaces

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog blog_le_of_le_pw le_of_pw_two_le le_of_pw_two_lt_succ lt_blog_all)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open BehrendOriginalPlaces (coefficient)
open BehrendSelectedOriginalPlaces (selectedPlaces selected_place_ratio)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds fieldExponent field_exponent_binary_bound nearRank auxiliaryRank placePeriod placePeriodExponent place_period_bounds)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor nearExponent)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleMultiple (weightBase)
open PrimeRemainderAdmissibleSeparation (near_bound_at_original_scales)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff terminalComparisons)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

def width (t : PTm 1) : PTm 1 := num 11*(nearExponent t+two)

def fixedPlaces (s : Inputs) (n t : PTm 1) : PTm 1 :=
  selectedPlaces (width t) (atNear s n t).geometry.scale s.leftModulus (fieldExponent n)

def totalPlaceCount (n : PTm 1) : PTm 1 :=
  coefficient (placePeriodExponent (fieldExponent n))*pw two (fieldExponent n)

/-- The computed scale and original field exponent bound the box
on both sides, before selecting the actual place list. -/
theorem field_fit (s : Inputs) (n t : PTm 1) (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n) :
    let a := (atNear s n t).geometry.scale
    let S := pw two (fieldExponent n)
    Γ ⊢[PRAAx] le one a ⋏ le one (width t) ⋏ le a S ⋏ le S (pw a (width t)) := by
  intro a S
  let m := nearRank n
  let k := nearExponent t
  have guards := cofinal_guards s n t large
  have aLarge := guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have ha4 : Γ ⊢[PRAAx] le (num 4) a := le_trans (le_of_eq_add (d := num 62497) (by ipra_ring)) aLarge
  have ha := le_trans (Common.one_le_succ (num 3)) ha4
  have hk : Γ ⊢[PRAAx] le one k := le_trans (Common.one_le_succ (num 62500))
    (le_add_right (num 62501) (num 214*t))
  have hn := le_trans (pw_one_le ha k) guards.andE₁.andE₁
  have hm : Γ ⊢[PRAAx] le one m := pw_one_le Common.one_le_two _
  have rank := admissible_rank_bounds n hn
  have read : Γ ⊢[PRAAx] S ≐ pw m (num 22) := rank.andE₂.andE₂.andE₂.andE₂
  have hWidth : Γ ⊢[PRAAx] le one (width t) := Common.one_le_mul _ _ (Common.one_le_succ (num 10))
    (le_trans hk (le_add_right k two))
  have lower : Γ ⊢[PRAAx] le a S := le_trans (le_trans (le_base_pw hk) guards.andE₁.andE₁)
    (le_trans rank.andE₁ (le_congr (Common.pw_two m) read.eqSymm
      (pw_le_pw_exp hm (le_of_eq_add (d := num 20) (by ipra_ring)))))
  have scaled : Γ ⊢[PRAAx] le (num 4*n) (pw a (k+two)) :=
    le_congr (.eqRefl _) ((mul_comm a _).eqTrans ((pw_succ a (succ k)).eqSymm.eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl a)))) (Common.mul_le_mul ha4 (le_of_lt guards.andE₁.andE₂))
  have mTop := le_trans rank.andE₂.andE₁ scaled
  have left : Γ ⊢[PRAAx] pw (m*m) (num 11) ≐ S := (congrAp2 powF (.eqRefl _) (Common.pw_two m).eqSymm).eqTrans
    ((pw_pow m two (num 11)).eqTrans ((congrAp2 powF (by ipra_ring) (.eqRefl m)).eqTrans read.eqSymm))
  have right : Γ ⊢[PRAAx] pw (pw a (k+two)) (num 11) ≐ pw a (width t) :=
    (pw_pow a (k+two) (num 11)).eqTrans (congrAp2 powF (mul_comm _ _) (.eqRefl a))
  exact .andI ha (.andI hWidth (.andI lower (le_congr left right (pw_le_pw (num 11) mTop))))

/-- At the original physical scale the computed list pays the ratio
used by the actual paired prime window. -/
theorem fixed_place_ratio (s : Inputs) (n t : PTm 1) (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (room : Γ ⊢[PRAAx] le (pw (two*placePeriod (fieldExponent n)) (width t)) (atNear s n t).geometry.scale) :
    Γ ⊢[PRAAx] le one (length (fixedPlaces s n t)) ⋏
      le (totalPlaceCount n) (length (fixedPlaces s n t)*pw (atNear s n t).geometry.scale (num 6)) := by
  have scale := field_fit s n t large
  exact selected_place_ratio (width t) (atNear s n t).geometry.scale s.leftModulus (fieldExponent n)
    scale.andE₂.andE₁ scale.andE₁ scale.andE₂.andE₂.andE₁ scale.andE₂.andE₂.andE₂ room

private def periodCost (t : PTm 1) : PTm 1 := num 162*(num 11*succ (nearExponent t)+num 22)

/-- A single cutoff floor for both the prime window and the computed
place list at the original near scale. -/
def cutoffWithPlaces (s : Inputs) (t : PTm 1) : PTm 1 :=
  cutoffFloor s t+pw two (nearExponent t*DyadicPolynomialBound.threshold (periodCost t) (width t))

/-- The fixed-place radix fits at every cutoff beyond the computed
threshold for the requested near exponent. -/
theorem radix_room (s : Inputs) (n t : PTm 1) (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n) :
    let a := (atNear s n t).geometry.scale
    Γ ⊢[PRAAx] le (pw (two*placePeriod (fieldExponent n)) (width t)) a := by
  intro a
  let k := nearExponent t
  let j := quo (blog n) k
  let S := fieldExponent n
  let R := DyadicPolynomialBound.threshold (periodCost t) (width t)
  have baseLarge : Γ ⊢[PRAAx] le (cutoffFloor s t) n := le_trans (le_add_right _ _) large
  have extra : Γ ⊢[PRAAx] le (pw two (k*R)) n := le_trans (le_add_left _ _) large
  have hk : Γ ⊢[PRAAx] le one k := le_trans (Common.one_le_succ (num 62500)) (le_add_right _ _)
  have jRoom : Γ ⊢[PRAAx] le R j := Division.le_quo_of_mul_le (Common.pos_of_one_le hk)
    (le_of_pw_two_lt_succ (lt_of_le_of_lt extra (lt_blog_all n)))
  have hj : Γ ⊢[PRAAx] le one j := le_trans (pw_one_le Common.one_le_two _) jRoom
  have aTwo : Γ ⊢[PRAAx] le two a := le_congr (pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hj)
  have hS : Γ ⊢[PRAAx] le one S := le_of_pw_two_le (le_congr (pw_one two).eqSymm (.eqRefl _)
    (le_trans aTwo (field_fit s n t baseLarge).andE₂.andE₂.andE₁))
  have room := (cofinal_guards s n t baseLarge).andE₁.andE₂
  have xLog : Γ ⊢[PRAAx] le (blog n) (j*succ k) := blog_le_of_le_pw
    (le_congr (.eqRefl _) (pw_pow two j (succ k)) (le_of_lt room))
  have field : Γ ⊢[PRAAx] le S ((num 11*succ k+num 22)*j) := le_trans (field_exponent_binary_bound n)
    (le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (mul_le_mul_left (num 11) xLog)
      (le_congr (Common.mul_one_right (num 22)) (.eqRefl _) (mul_le_mul_left (num 22) hj))))
  have period : Γ ⊢[PRAAx] le (two*placePeriod S) (periodCost t*j) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_left two (place_period_bounds S hS).andE₂))
      (le_congr (.eqRefl _) (mul_assoc (num 162) (num 11*succ k+num 22) j).eqSymm
        (mul_le_mul_left (num 162) field))
  exact le_trans (pw_le_pw (width t) period) (DyadicPolynomialBound.dominates (periodCost t) (width t) j jRoom)

/-- Use the selected place list from the original field exponent in
the cofinal remainder comparison. -/
theorem near_bound_with_computed_places (s : Inputs)
    (n t M familyRank dim height vp vm gp gm eu el : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one familyRank)
    (hrv : Γ ⊢[PRAAx] le familyRank dim)
    (terminal : let config := atNear s n t
      let u := length (fixedPlaces s n t)
      let c := totalPlaceCount n
      let N := selectedCutoff config u c
      let q := conductor s.leftModulus n
      Γ ⊢[PRAAx] terminalComparisons config u c n (nearRank n) (logNumerator M q N) (logDenominator M N)
        familyRank dim (weightBase q N) height vp vm gp gm eu el) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x)) (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  have baseLarge : Γ ⊢[PRAAx] le (cutoffFloor s t) n := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s n t baseLarge (radix_room s n t large)
  exact near_bound_at_original_scales s n t (length (fixedPlaces s n t)) (totalPlaceCount n)
    config.geometry.scale M familyRank dim height vp vm gp gm eu el srcF srcG baseLarge ratio.andE₁
    (le_refl _) ratio.andE₂ hM hr hrv terminal

/-- The earlier form of the comparison: the number of selected columns is
the auxiliary rank, the least power of three that covers the fifth power
of the near cutoff. -/
theorem near_bound_at_auxiliary_rank (s : Inputs) (n t M dim height vp vm gp gm eu el : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hrv : Γ ⊢[PRAAx] le (auxiliaryRank n) dim)
    (terminal : let config := atNear s n t
      let u := length (fixedPlaces s n t)
      let c := totalPlaceCount n
      let N := selectedCutoff config u c
      let q := conductor s.leftModulus n
      Γ ⊢[PRAAx] terminalComparisons config u c n (nearRank n) (logNumerator M q N) (logDenominator M N)
        (auxiliaryRank n) dim (weightBase q N) height vp vm gp gm eu el) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x)) (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) :=
  near_bound_with_computed_places s n t M (auxiliaryRank n) dim height vp vm gp gm eu el srcF srcG large hM
    (pw_one_le (Common.one_le_succ two) _) hrv terminal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalPlaces
