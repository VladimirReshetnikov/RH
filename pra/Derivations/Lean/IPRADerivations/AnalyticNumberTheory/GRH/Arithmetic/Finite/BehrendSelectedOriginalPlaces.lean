import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendOriginalPlaces
import IPRADerivations.Combinatorics.Behrend.BehrendShellScale
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks

/-! Construct the original place list at the admissible scale `W`.
The fourth-power estimate for its length implies the sixth-power
estimate used in the signed window. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendSelectedOriginalPlaces

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open BehrendOriginalPlaces (coefficient l0 placeList place_list_distinct place_list_length place_list_member q1 radix)
open LeanProofs.IPRA.Combinatorics.BehrendShellScale (selected_shell_budget_fourth side)
open PrimeRemainderAdmissibleRanks (placePeriod placePeriodExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original unit markings at the computed positive box side. -/
def selectedPlaces (N W q s : PTm n) : PTm n :=
  placeList N (side (pw two s) N W) q (placePeriodExponent s) s

section Count

variable (N W q s : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hW : Γ ⊢[PRAAx] le one W)
    (lo : Γ ⊢[PRAAx] le W (pw two s)) (hi : Γ ⊢[PRAAx] le (pw two s) (pw W N))
    (room : Γ ⊢[PRAAx] le (pw (two*placePeriod s) N) W)
include hN lo hi room

/-- The selected radix fits the generator order, and the full count
is at most `W^4` times the length of the list. -/
theorem selected_place_count_fourth :
    let H := side (pw two s) N W
    let d := placePeriodExponent s
    Γ ⊢[PRAAx] le one H ⋏ le (pw (radix H d) N) (pw two s) ⋏
      le (coefficient d*pw two s) (pw W (num 4)*length (selectedPlaces N W q s)) := by
  intro H d
  ipra_rw [place_list_length N H q d s]
  exact selected_shell_budget_fourth _ _ _ _ hN lo hi (pw_one_le (Common.one_le_succ two) d) room

/-- The full count is positive, so the selected list is nonempty. -/
theorem selected_place_ratio_fourth :
    let U := length (selectedPlaces N W q s)
    let C := coefficient (placePeriodExponent s)*pw two s
    Γ ⊢[PRAAx] le one U ⋏ le C (U*pw W (num 4)) := by
  intro U C
  have count := (selected_place_count_fourth N W q s hN lo hi room).andE₂.andE₂
  have pos : Γ ⊢[PRAAx] le one C := by ipra_pos using [C, coefficient, l0]
  exact .andI (OrderTactics.one_le_of_mul_right (le_trans pos count))
    (le_congr (.eqRefl _) (mul_comm _ _) count)

include hW

/-- The sixth-power bound for the original scale. -/
theorem selected_place_count :
    let H := side (pw two s) N W
    let d := placePeriodExponent s
    Γ ⊢[PRAAx] le one H ⋏ le (pw (radix H d) N) (pw two s) ⋏
      le (coefficient d*pw two s) (pw W (num 6)*length (selectedPlaces N W q s)) := by
  intro H d
  have h := selected_place_count_fourth N W q s hN lo hi room
  exact .andI h.andE₁ (.andI h.andE₂.andE₁
    (le_trans h.andE₂.andE₂ (mul_le_mul_right _ (pw_le_pw_exp hW (by ipra_le 2)))))

/-- The ratio used by the signed window. -/
theorem selected_place_ratio :
    let U := length (selectedPlaces N W q s)
    let C := coefficient (placePeriodExponent s)*pw two s
    Γ ⊢[PRAAx] le one U ⋏ le C (U*pw W (num 6)) :=
  .andI (selected_place_ratio_fourth N W q s hN lo hi room).andE₁
    (le_congr (.eqRefl _) (mul_comm _ _) (selected_place_count N W q s hN hW lo hi room).andE₂.andE₂)

end Count

/-- The selected list contains actual class-minus-one unit markings. -/
theorem selected_place_member (N W q s i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h4 : Γ ⊢[PRAAx] dvd (two*two) q)
    (live : Γ ⊢[PRAAx] lt i (length (selectedPlaces N W q s))) :
    let Q := q1 q (placePeriodExponent s) s
    let p := entry (selectedPlaces N W q s) i
    Γ ⊢[PRAAx] lt p Q ⋏ gcd p Q ≐ one ⋏ rem (p+one) q ≐ zero := by
  intro Q p
  let H := side (pw two s) N W
  let d := placePeriodExponent s
  exact place_list_member N H q d s i (Common.pos_of_one_le hq) h4
    (lt_congr (.eqRefl _) (place_list_length N H q d s) live)

/-- The finite enumeration has distinct markings at every two live
indices, using the computed radix-room bound. -/
theorem selected_places_distinct (N W q s i j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hW : Γ ⊢[PRAAx] le one W)
    (lo : Γ ⊢[PRAAx] le W (pw two s)) (hi : Γ ⊢[PRAAx] le (pw two s) (pw W N))
    (room : Γ ⊢[PRAAx] le (pw (two*placePeriod s) N) W)
    (hq : Γ ⊢[PRAAx] le one q) (h4 : Γ ⊢[PRAAx] dvd (two*two) q)
    (order : Γ ⊢[PRAAx] lt i j) (live : Γ ⊢[PRAAx] lt j (length (selectedPlaces N W q s))) :
    Γ ⊢[PRAAx] neg (entry (selectedPlaces N W q s) i ≐ entry (selectedPlaces N W q s) j) := by
  let H := side (pw two s) N W
  let d := placePeriodExponent s
  have paid := selected_place_count N W q s hN hW lo hi room
  exact place_list_distinct N H q d s i j paid.andE₁ (Common.pos_of_one_le hq) h4 paid.andE₂.andE₁ order
    (lt_congr (.eqRefl _) (place_list_length N H q d s) live)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendSelectedOriginalPlaces
