import IPRADerivations.Foundations.EvenDifference
import IPRADerivations.Combinatorics.WeightedTests.SpreadNinthPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselCofinal

/-! # The near cutoff pays for the frame multiplicity exponent

The power comparison only needs the square of the minimum near
base. The cofinal guard supplies its 2500th power. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPairCofinal

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (ninth_power)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderAdmissibleRanks (nearRank admissible_rank_bounds auxiliary_rank_odd)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank near_rank)

theorem even_rank {n : ℕ} {Γ : List (Fm PTm n)} {x : PTm n}
    (hx : Γ ⊢[PRAAx] le two x) :
    Γ ⊢[PRAAx] sourceRank x ≐ two * quo (sourceRank x) two := by
  exact LeanProofs.IPRA.Foundations.EvenDifference.odd_sub
    (auxiliary_rank_odd x (le_trans Common.one_le_two hx))
    (w := succ (rank (nearRank x))) ((near_rank x hx).eqTrans (by unfold SpreadLinkRatio.lifts; ipra_ring))

theorem floor_square {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le (num 62501 * num 62501) x := by
  let a := (atNear s x t).geometry.scale
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,ax,ha,_⟩
  have pos : Γ ⊢[PRAAx] le one a := le_trans (by ipra_le!) ha
  exact le_trans (Common.mul_le_mul ha ha) (le_trans
    (le_congr (Common.pw_two a) (.eqRefl _) (pw_le_pw_exp pos (by ipra_le!))) ax)

theorem capacity {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le (num 32000 * pw (succ (rank (nearRank x))) (num 9)) (sourceRank x) := by
  have square := floor_square s x t large
  have hx : Γ ⊢[PRAAx] le two x := le_trans (by ipra_le!) square
  have bounds := admissible_rank_bounds x (le_trans Common.one_le_two hx)
  exact ninth_power square bounds.andE₂.andE₁ (near_rank x hx) bounds.andE₂.andE₂.andE₁

#print axioms even_rank
#print axioms capacity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPairCofinal
