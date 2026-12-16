import IPRADerivations.Combinatorics.WeightedTests.SpreadUpperClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassFormula

/-! The upper estimate for the same selected prime and later π
observation as in `SpreadLinkChosenPrime.chosen`. The only additional
precision requirement concerns the root discriminant. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkUpperClock

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Combinatorics.WeightedTests.SpreadUpperClock (transfer)
open FinalLevelCofinalPower (piBracketConclusion cofinal_width_reserve)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cofinal_cutoff_bounds farCutoff windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open SpreadLinkChosenPrime (rank selected near_rank)
open SpreadLinkRatio (lifts places combined)
open SpreadLinkRoot (weights root)

theorem chosen {Γ : List (Fm PTm 1)} (s : Inputs) (x t D j W : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus x))
    (hd : Γ ⊢[PRAAx] le one D)
    (cost : Γ ⊢[PRAAx] le (two*lifts (rank (nearRank x))) W)
    (clock : Γ ⊢[PRAAx] piBracketConclusion s x t D j) :
    let f := fullCount s.leftModulus x
    let b := cofinalBase s x t
    let w := offWeight x (farCutoff s x t) b
    let u := length (fixedPlaces s x t)
    let M := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
    let ρ := rank (nearRank x)
    let P := combined (weights b w u f) (root D f W*FinalLevelPiBracket.piDen j) ρ f
    let Q := combined one (W*(two*FinalLevelPiBracket.piNum j)) ρ f
    Γ ⊢[PRAAx] le (pw (selected s x t D) (two*f)*pw b (num 14*f)*pw Q two)
      (pw (pw M (places ρ f)*P) two) := by
  intro f b w u M ρ P Q
  have hx := (SpreadBesselCofinal.base s x t srcF srcG large).andE₂.andE₂.andE₁
  have scale := (cofinal_cutoff_bounds s x t srcF srcG large).andE₁
  have width : Γ ⊢[PRAAx] le one (windowWidth s x t) :=
    pw_one_le (le_trans (Common.one_le_succ (num 62500)) scale) two
  have lo := (SpreadLinkFactors.root_interval D f W D hf hd
    (le_base_pw (Common.one_le_mul _ _ Common.one_le_two hf))).andE₁
  exact transfer b w u M (selected s x t D) (nearRank x) ρ f D
    (two*FinalLevelPiBracket.piNum j) (FinalLevelPiBracket.piDen j) W (root D f W)
    (windowWidth s x t) (near_rank x (le_trans (by ipra_le!) hx)) cost lo
    (SpreadMassFormula.root_upper D f W hf) width (cofinal_width_reserve s x t srcF srcG large)
    clock.andE₂.andE₂.andE₂

#print axioms chosen

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkUpperClock
