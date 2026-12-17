import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCofinalCharges
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSelected
import IPRADerivations.Foundations.AdjacentCollapse

/-! # The scalar period and source dimensions at the selected prime

Use the lower power bound in the prime selection and the full place
count of the cofinal source. Count all source columns in the price
and in the translate estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis.RationalNonnegativePowerOrder (natural_power_order_reflect)
open LeanProofs.IPRA.Foundations.AdjacentCollapse (power_step)
open PrimeRemainderAdmissibleRanks (nearRank admissible_rank_bounds)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (base)
open TerminalLatticeSample (charges)
open TerminalRateSelected (selected_power limit far_le_base)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (x t M D : PTm 1)

/-- The number of places used to form the residue box counts all
unit classes, including those away from the selected near places. -/
theorem places_at (p : PTm 1)
    (left : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (right : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x) :
    let w := data S x t M p
    Γ ⊢[PRAAx] le one w.placeCount ⋏ le w.placeCount w.base := by
  intro w
  have fibre := TerminalGainCofinalPlaces.fibre_read (Γ := Γ) S.leftModulus x
  have far := far_cutoff_guards S x t left right large
  have hc := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) fibre far.andE₂.andE₁)
  have tot := CenteredGeometricPrimeModelGuard.totient_positive S.leftModulus left.andE₁
  refine .andI (Common.one_le_mul _ _ hc tot) ?_
  exact le_trans (le_congr (.eqRefl _) fibre.eqSymm (mul_le_mul_left _ (Totient.phi_le_self _)))
    (le_trans far.andE₂.andE₂ (far_le_base S x t left right large))

theorem lifts_large (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x) :
    Γ ⊢[PRAAx] le (num 10) (nearRank x) := by
  have g := cofinal_guards S x t (le_trans (le_add_right _ _) large)
  have big := g.andE₂.andE₂.andE₂.andE₂
  have hx : Γ ⊢[PRAAx] le (num 100) x :=
    le_trans (le_of_eq_add (d := num 62401) (by ipra_ring)) (le_trans big.andE₂.andE₁
      (le_trans (le_base_pw (Common.one_le_succ (num 2499))) big.andE₁))
  have root := (admissible_rank_bounds x (le_trans (by ipra_le!) hx)).andE₁
  exact natural_power_order_reflect _ _ two Common.one_le_two
    (le_congr (pw_numeral 10 2).eqSymm (Common.pw_two _).eqSymm (le_trans hx root))

def interior := pred (pred (level S x t D))

theorem selected_parameters (s : PTm 1)
    (left : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (right : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) S.leftModulus)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S x)) :
    let p := level S x t D
    let w := data S x t M p
    let z := interior S x t D
    Γ ⊢[PRAAx] p ≐ succ (succ z) ⋏ le (pw (base S x t) (num 9)) (succ z) ⋏
      le one w.placeCount ⋏ le w.placeCount w.base ⋏ charges w s s := by
  intro p w z
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have selection := selected_power S x t M D left right large orig div bounds.andE₁ bounds.andE₂
  have high := selection.andE₁.andE₂.andE₂.andE₂.andE₁
  have big := (far_cutoff_guards S x t left right places).andE₁
  have hb := le_trans big (far_le_base S x t left right places)
  have step := power_step _ (num 9) hb
  have period := le_trans step (le_trans
    (pw_le_pw_exp (le_trans Common.one_le_two hb) (lifts_large S x t places)) selection.andE₂)
  have hp := le_trans big high
  have hp₁ := Common.pos_of_two_le hp
  have hp₂ := Common.pos_of_one_le (Common.le_of_lt_succ (le_congr (.eqRefl _) hp₁ hp))
  have id : Γ ⊢[PRAAx] p ≐ succ (succ z) := hp₁.eqTrans (congrSucc hp₂)
  have f := places_at S x t M p left right places
  exact .andI id (.andI (Common.le_of_lt_succ (le_congr (.eqRefl _) id period))
    (.andI f.andE₁ (.andI f.andE₂
      (TerminalCofinalCharges.of_guards S x t M p s s left right places hM high (by ipra_le!)))))

#print axioms places_at
#print axioms lifts_large
#print axioms selected_parameters

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
