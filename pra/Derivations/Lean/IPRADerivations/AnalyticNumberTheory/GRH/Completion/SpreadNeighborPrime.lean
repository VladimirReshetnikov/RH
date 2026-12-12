import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowSupplyTower
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.PrimeReading
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler

/-! A computed prime congruent to one modulo 4q above any given
floor. Specialize the tower argument to
PrimeWindowTowerFinalSupply.tower_supply in the global consumer.
A=1 suffices because the start is exactly 2^W. The parameter q
can include the conductors of all fields to be split. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPrime

open_ipra
open PrimeWindowSupplyTower (towerSupply start_supply_of_tower)
open PrimeWindowSupplyReduction (start_supply_at)
open PrincipalLevelPrimeWindowScan (selectInterval subst_selectInterval select_interval_spec)
open LeanProofs.IPRA.Analysis.RationalClosure (succ_le_two_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def base (q : PTm n) := two*two*q

def width (T : PTm 2) (q F : PTm n) := pw (base q) two + inst2 T (base q) one + F

def select (T : PTm 2) (q F : PTm n) :=
  let L := pw two (width T q F)
  selectInterval (pw (base q) two) L (L*L)

ipra_subst base
ipra_subst width [subst_base]
ipra_subst select [subst_base,subst_width,subst_selectInterval]

private theorem four (q : PTm n) : Γ ⊢[PRAAx] dvd (two*two) (base q) := by
  have h : Γ ⊢[PRAAx] le two (two*two) := by ipra_le!
  exact (div_mod_unique_at (Common.pos_of_two_le h) (add_zero (two*two*q)).eqSymm
    (le_trans Common.one_le_two h)).andE₂

private theorem lower_modulus {P M : PTm n} (hM : Γ ⊢[PRAAx] le two M)
    (h : Γ ⊢[PRAAx] rem P (pw M two) ≐ one) :
    Γ ⊢[PRAAx] rem P M ≐ one := by
  have large : Γ ⊢[PRAAx] le two (pw M two) := by
    ipra_rw [Common.pw_two]
    ipra_le! with [hM]
  exact (Division.rem_rem_of_mul (Common.pos_of_two_le hM) (Common.pos_of_two_le large)
    (Common.pw_two M)).eqSymm.eqTrans ((congrAp2 remF h (.eqRefl _)).eqTrans (Euler.rem_small hM hM))

theorem selected (T : PTm 2) (tower : ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T)
    (q F : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let p := select T q F
    Γ ⊢[PRAAx] Primes.prime p ⋏ (rem p (base q) ≐ one) ⋏ lt F p := by
  let W := width T q F
  let M := base q
  have hM : Γ ⊢[PRAAx] le two M := by unfold M base; ipra_le! with [hq]
  have level : Γ ⊢[PRAAx] le (pw M two) (pw W one) := by
    ipra_rw [Common.pw_one]
    unfold W width M
    ipra_le!
  have clock : Γ ⊢[PRAAx] le (inst2 T M one) W := by unfold W width M; ipra_le!
  have supply := start_supply_of_tower T tower M one two W (le_trans Common.one_le_two hM)
    (four q) (le_refl two) level clock
  have row := select_interval_spec _ _ _ (start_supply_at _ _ _ (pw two W) supply (le_refl _)
    (by ipra_rw [Common.pw_one]; exact le_refl _))
  refine .andI (prime_of_test row.andE₁) (.andI (lower_modulus hM row.andE₂.andE₁) ?_)
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (succ_le_two_pow W)) row.andE₂.andE₂.andE₁
  unfold W width
  ipra_le!

#print axioms selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPrime
