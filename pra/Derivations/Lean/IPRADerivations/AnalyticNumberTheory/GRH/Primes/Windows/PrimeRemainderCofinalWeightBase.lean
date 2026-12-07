import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleMultiple
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleConductor

/-! Use the actual selected cutoff to compute the original weight base
and its arithmetic logarithm in the conditional near bound. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalWeightBase

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderAdmissibleConductor (conductor selected_conductor)
open PrimeRemainderAdmissibleMultiple (weightBase weightBaseHorizon weight_base_logs weight_base_window)
open PrimeRemainderAdmissibleRanks (nearRank place_ratio_payment)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cofinal_near_bound cutoffFloor)
open PrimeRemainderHarmonicBound (logNum remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedIntegerWindow (paired_integer_window)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff terminalComparisons)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

def logDenominator (M N : PTm 1) : PTm 1 := fact (weightBaseHorizon M N)

def logNumerator (M q N : PTm 1) : PTm 1 := logNum M (logDenominator M N) (weightBase q N)

/-- The actual selected cutoff supplies the interval used in both
arithmetic logarithms. The conductor factor is chosen before the base. -/
theorem selected_weight_base (s : Inputs) (n t u c a₀ M q : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ (atNear s n t).geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6)))
    (hM : Γ ⊢[PRAAx] le one M) (hq : Γ ⊢[PRAAx] le one q)
    (conductor : Γ ⊢[PRAAx] le q (selectedCutoff (atNear s n t) u c)) :
    let a := (atNear s n t).geometry.scale
    let N := selectedCutoff (atNear s n t) u c
    let b := weightBase q N
    let H := weightBaseHorizon M N
    let F := logDenominator M N
    let L := logNum M F N
    let B := logNumerator M q N
    Γ ⊢[PRAAx] dvd (q*N) b ⋏ le one F ⋏ le (M*N) H ⋏ le (M*b) H ⋏
      le (pw L (num 6)) (pw F (num 5)*B) ⋏ le B (pw a (num 25)*F) := by
  intro a N b H F L B
  let config := atNear s n t
  have guards := cofinal_guards s n t large
  have place := place_ratio_payment a a₀ u c s.leftModulus smallScale smallPlaces guards.andE₂.andE₂.andE₂.andE₁
  have w := paired_integer_window config u c srcF srcG guards.andE₂.andE₁ hu place
  have hN : Γ ⊢[PRAAx] le one N := le_trans (pw_one_le Common.one_le_two _) w.andE₁.andE₁
  have reserve := guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  exact .andI (weight_base_window q N hq hN conductor).andE₁
    (weight_base_logs a M q N reserve hM hq hN conductor w.andE₁.andE₂)

/-- Use the computed weight base and conductor in the power bound
with the fixed-place and terminal comparison inputs. -/
theorem near_bound_at_weight_base (s : Inputs)
    (n t u c a₀ M familyRank dim level height vp vm gp gm eu el : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ (atNear s n t).geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6)))
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one familyRank)
    (hrv : Γ ⊢[PRAAx] le familyRank dim)
    (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (terminal : let config := atNear s n t
      let N := selectedCutoff config u c
      let q := conductor s.leftModulus n
      Γ ⊢[PRAAx] terminalComparisons config u c n (nearRank n) (logNumerator M q N) (logDenominator M N)
        familyRank dim level height vp vm gp gm eu el) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x)) (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  let N := selectedCutoff config u c
  let q := conductor s.leftModulus n
  have hq := selected_conductor s n t u c a₀ srcF srcG large hu smallScale smallPlaces
  have weights := selected_weight_base s n t u c a₀ M q srcF srcG large hu smallScale smallPlaces hM hq.andE₁ hq.andE₂
  exact cofinal_near_bound s n t u c a₀ (logNumerator M q N) (logDenominator M N) familyRank dim level height vp vm gp gm eu el
    srcF srcG large hu smallScale smallPlaces weights.andE₂.andE₁ weights.andE₂.andE₂.andE₂.andE₂.andE₂
    hr hrv hLevel terminal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalWeightBase
