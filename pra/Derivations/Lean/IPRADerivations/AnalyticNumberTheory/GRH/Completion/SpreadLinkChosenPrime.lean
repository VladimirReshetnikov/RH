import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.FinalLevelCofinalPower

/-! The concrete arithmetic inputs of the link estimate. All later
π clocks use the same interval scan, and the parameter ρ is computed
from the cofinal near rank. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkChosenPrime

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalPower (piPrecision integralNumerator integralDenominator piBracketConclusion)
open FinalLevelPlaceCount (fullCount)
open FinalLevelPowerWindow (upper)
open FinalLevelRationalCutoff (roundUp)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (nearRank admissible_rank_bounds)
open PrimeRemainderCofinalPlaces (fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelPrimeWindowScan (selectInterval)
open SpreadLinkRatio (level lifts combined)
open SpreadLinkRoot (weights root transfer)

def rank {n : ℕ} (m : PTm n) := pred (quo m two)

private theorem power_rank {n : ℕ} {Γ : List (Fm PTm n)} (e : PTm n)
    (large : Γ ⊢[PRAAx] le two (pw two e*pw two e)) :
    Γ ⊢[PRAAx] pw two e ≐ lifts (rank (pw two e)) := by
  ipra_rcases zero_or_succ e as h | h with [large]
  · ipra_rw* [h,pw_zero] at large
    exact le_lt_absurd _ large (by ipra_le!)
  · have fac : _ ⊢[PRAAx] pw two e ≐ two*pw two (pred e) := ((congrAp2 powF h (.eqRefl two)).eqTrans
      (pw_succ two (pred e))).eqTrans (mul_comm _ _)
    have read := Division.quo_eq_mul (.eqRefl two) fac
    have succEq := Common.pos_of_one_le (pw_one_le (Γ := (e ≐ succ (pred e)) :: Γ) Common.one_le_two (pred e))
    unfold lifts rank
    ipra_rw [read]
    exact fac.eqTrans ((congrMul (.eqRefl _) succEq).eqTrans (by ipra_ring))

theorem near_rank {n : ℕ} {Γ : List (Fm PTm n)} (x : PTm n)
    (hx : Γ ⊢[PRAAx] le two x) :
    Γ ⊢[PRAAx] nearRank x ≐ lifts (rank (nearRank x)) := by
  have large := le_trans hx (admissible_rank_bounds x (le_trans Common.one_le_two hx)).andE₁
  unfold nearRank at large ⊢
  exact power_rank _ large

def selected (s : Inputs) (x t D : PTm 1) :=
  let k := piPrecision s x
  let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
  let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
  let E := levelPower (fullCount s.leftModulus x)
  selectInterval (progressionModulus s.leftModulus s.twist x)
    (roundUp U V E) (upper U V E (windowWidth s x t))

theorem chosen {Γ : List (Fm PTm 1)} (s : Inputs) (x t D j W : PTm 1)
    (hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus x))
    (hx : Γ ⊢[PRAAx] le two x)
    (clock : Γ ⊢[PRAAx] piBracketConclusion s x t D j) :
    let f := fullCount s.leftModulus x
    let b := cofinalBase s x t
    let w := offWeight x (farCutoff s x t) b
    let u := length (fixedPlaces s x t)
    let M := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
    let ρ := rank (nearRank x)
    Γ ⊢[PRAAx] level b M (selected s x t D) f ρ
      (combined (weights b w u f) (root D f W*FinalLevelPiBracket.piDen j) ρ f)
      (combined one (W*(two*FinalLevelPiBracket.piNum j)) ρ f) := by
  intro f b w u M ρ
  exact transfer b w u M (selected s x t D) (nearRank x) ρ f D
    (two*FinalLevelPiBracket.piNum j) (FinalLevelPiBracket.piDen j) W hf
    (near_rank x hx) clock.andE₂.andE₂.andE₁

#print axioms chosen

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkChosenPrime
