import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendSelectedOriginalPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleSeparation

/-! Attach the computed original place list to the cofinal source
configuration, using the field exponent at the actual near rank. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalPlaces

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open BehrendOriginalPlaces (coefficient)
open BehrendSelectedOriginalPlaces (selectedPlaces selected_place_ratio)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds fieldExponent nearRank auxiliaryRank placePeriod placePeriodExponent)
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

/-- Use the selected place list from the original field exponent in
the cofinal remainder comparison. -/
theorem near_bound_with_computed_places (s : Inputs) (n t M dim height vp vm gp gm eu el : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (room : Γ ⊢[PRAAx] le (pw (two*placePeriod (fieldExponent n)) (width t)) (atNear s n t).geometry.scale)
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
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  have ratio := fixed_place_ratio s n t large room
  exact near_bound_at_original_scales s n t (length (fixedPlaces s n t)) (totalPlaceCount n)
    config.geometry.scale M dim height vp vm gp gm eu el srcF srcG large ratio.andE₁
    (le_refl _) ratio.andE₂ hM hrv terminal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalPlaces
