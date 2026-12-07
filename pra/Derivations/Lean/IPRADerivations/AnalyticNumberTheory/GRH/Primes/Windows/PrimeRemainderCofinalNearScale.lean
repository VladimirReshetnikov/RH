import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNearPowerBound

/-! A primitive-recursive cutoff floor for the fixed premises of the
paired near estimate at any requested exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalNearScale

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderAdmissibleScale (chosenNearScale chosen_near_scale_bounds)
open PrimeRemainderCenterName (source)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderNearPowerBound (paired_near_power_bound)
open PrimeRemainderPairScale (pairScaleFloor)
open PrimeRemainderPairedNearBound (nearSource terminalComparisons)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

def nearExponent (t : PTm 1) : PTm 1 := num 62501+num 214*t

def toleranceExponent (t : PTm 1) : PTm 1 := num 13+(nearExponent t+two)

/-- Supply the canonical scale and tolerance exponent for the two sources. -/
def atNear (s : Inputs) (n t : PTm 1) : Inputs :=
  { s with
    geometry := { s.geometry with scale := chosenNearScale n (nearExponent t) }
    exponent := toleranceExponent t }

private def cost (s : Inputs) (t : PTm 1) : PTm 1 :=
  nearExponent t+(num 1000000*succ (nearExponent t)+(pairScaleFloor s.leftModulus s.rightModulus s.twist s.length (toleranceExponent t)+
    ((num 11*phi s.leftModulus+one)+s.leftModulus)))

/-- The cutoff floor pays both source thresholds and the near power loss. -/
def cutoffFloor (s : Inputs) (t : PTm 1) : PTm 1 := pw two (nearExponent t*cost s t)

theorem cofinal_guards (s : Inputs) (n t : PTm 1) (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n) :
    let k := nearExponent t
    let a := (atNear s n t).geometry.scale
    Γ ⊢[PRAAx] (le (pw a k) n ⋏ lt n (pw a (succ k))) ⋏
      le (pairScaleFloor s.leftModulus s.rightModulus s.twist s.length (toleranceExponent t)) a ⋏
      le (num 11*phi s.leftModulus+one) a ⋏ le s.leftModulus (pw a (num 6)) ⋏
      le (pw a (num 2500)) n ⋏ le (num 62501) a ⋏ le (num 1000000*succ k) a := by
  intro k a
  let J := pairScaleFloor s.leftModulus s.rightModulus s.twist s.length (toleranceExponent t)
  let P := num 11*phi s.leftModulus+one
  let R := cost s t
  have kpos : Γ ⊢[PRAAx] le one k :=
    le_trans (Common.one_le_succ (num 62500)) (le_add_right (num 62501) (num 214*t))
  have kRange : Γ ⊢[PRAAx] le k R := le_add_right k _
  have bounds := chosen_near_scale_bounds n k R kpos kRange large
  have room : Γ ⊢[PRAAx] le R a := le_trans (amplitude_absorb R) bounds.andE₁
  have costs : Γ ⊢[PRAAx] le (num 1000000*succ k+(J+(P+s.leftModulus))) a := le_trans (le_add_left _ k) room
  have charges : Γ ⊢[PRAAx] le (J+(P+s.leftModulus)) a := le_trans (le_add_left _ (num 1000000*succ k)) costs
  have far : Γ ⊢[PRAAx] le (num 1000000*succ k) a := le_trans (le_add_right _ _) costs
  have floor : Γ ⊢[PRAAx] le J a := le_trans (le_add_right J _) charges
  have extra : Γ ⊢[PRAAx] le (P+s.leftModulus) a := le_trans (le_add_left _ J) charges
  have loss : Γ ⊢[PRAAx] le P a := le_trans (le_add_right P _) extra
  have modulus : Γ ⊢[PRAAx] le s.leftModulus (pw a (num 6)) :=
    le_trans (le_add_left s.leftModulus P) (le_trans extra (le_base_pw (Common.one_le_succ (num 5))))
  have ha : Γ ⊢[PRAAx] le one a := pw_one_le Common.one_le_two _
  have kLarge : Γ ⊢[PRAAx] le (num 62501) k := le_add_right (num 62501) (num 214*t)
  have klog : Γ ⊢[PRAAx] le (num 2500) k :=
    le_trans (le_of_eq_add (d := num 60001) (by ipra_ring)) kLarge
  exact .andI bounds.andE₂ (.andI floor (.andI loss (.andI modulus
    (.andI (le_trans (pw_le_pw_exp ha klog) bounds.andE₂.andE₁)
      (.andI (le_trans kLarge (le_trans kRange room)) far)))))

/-- Once the near cutoff exceeds the explicit floor, the fixed places
and terminal data give the requested positive-remainder power bound. -/
theorem cofinal_near_bound (s : Inputs)
    (n t u c a₀ logB logDen familyRank dim level height vp vm gp gm eu el : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ (atNear s n t).geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6)))
    (logPositive : Γ ⊢[PRAAx] le one logDen)
    (logBound : Γ ⊢[PRAAx] le logB (pw (atNear s n t).geometry.scale (num 25)*logDen))
    (hr : Γ ⊢[PRAAx] le one familyRank)
    (hrv : Γ ⊢[PRAAx] le familyRank dim)
    (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (terminal : Γ ⊢[PRAAx] terminalComparisons (atNear s n t) u c n (nearRank n) logB logDen familyRank
      dim level height vp vm gp gm eu el) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x)) (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  have guards := cofinal_guards s n t large
  exact paired_near_power_bound config u c n a₀ (nearExponent t) t logB logDen
    familyRank dim level height vp vm gp gm eu el srcF srcG guards.andE₂.andE₁ guards.andE₁
    guards.andE₂.andE₂.andE₁ (le_add_left (num 214*t) (num 62501)) hu smallScale smallPlaces
    guards.andE₂.andE₂.andE₂.andE₁ (le_refl (toleranceExponent t)) logPositive logBound hr hrv hLevel terminal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalNearScale
