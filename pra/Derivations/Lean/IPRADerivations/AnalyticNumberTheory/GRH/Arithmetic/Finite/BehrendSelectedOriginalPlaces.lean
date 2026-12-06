import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendOriginalPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendShellScale
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks

/-! Construct the actual original place list from the field exponent
and the smaller admissible scale. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendSelectedOriginalPlaces

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open BehrendOriginalPlaces (coefficient l0 placeList place_list_distinct place_list_length place_list_member q1 radix)
open BehrendShellScale (selected_shell_budget side)
open PrimeRemainderAdmissibleRanks (placePeriod placePeriodExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original unit markings at the computed positive box side. -/
def selectedPlaces (N W q s : PTm n) : PTm n :=
  placeList N (side (pw two s) N W) q (placePeriodExponent s) s

/-- The selected list supplies the full original place-count payment
and its radix fits the dyadic generator order. -/
theorem selected_place_count (N W q s : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hW : Γ ⊢[PRAAx] le one W)
    (lo : Γ ⊢[PRAAx] le W (pw two s)) (hi : Γ ⊢[PRAAx] le (pw two s) (pw W N))
    (room : Γ ⊢[PRAAx] le (pw (two*placePeriod s) N) W) :
    let H := side (pw two s) N W
    let d := placePeriodExponent s
    Γ ⊢[PRAAx] le one H ⋏ le (pw (radix H d) N) (pw two s) ⋏
      le (coefficient d*pw two s) (pw W (num 6)*length (selectedPlaces N W q s)) := by
  intro H d
  have hPeriod : Γ ⊢[PRAAx] le one (placePeriod s) := pw_one_le (Common.one_le_succ two) d
  have pay := selected_shell_budget (pw two s) N W (placePeriod s) hW hN lo hi hPeriod room
  exact .andI pay.andE₁ (.andI pay.andE₂.andE₁ (le_congr (.eqRefl _)
    (congrMul (.eqRefl _) (place_list_length N H q d s).eqSymm) pay.andE₂.andE₂))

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

/-- The literal place count satisfies the signed window's fixed
ratio condition and is positive. -/
theorem selected_place_ratio (N W q s : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hW : Γ ⊢[PRAAx] le one W)
    (lo : Γ ⊢[PRAAx] le W (pw two s)) (hi : Γ ⊢[PRAAx] le (pw two s) (pw W N))
    (room : Γ ⊢[PRAAx] le (pw (two*placePeriod s) N) W) :
    let U := length (selectedPlaces N W q s)
    let C := coefficient (placePeriodExponent s)*pw two s
    Γ ⊢[PRAAx] le one U ⋏ le C (U*pw W (num 6)) := by
  intro U C
  let d := placePeriodExponent s
  have count := (selected_place_count N W q s hN hW lo hi room).andE₂.andE₂
  have hC : Γ ⊢[PRAAx] le one C := Common.one_le_mul _ _
    (Common.one_le_mul (num 3) (l0 d) (Common.one_le_succ two) (pw_one_le (Common.one_le_succ two) d))
    (pw_one_le Common.one_le_two s)
  have hU : Γ ⊢[PRAAx] le one U := by
    refine .orE (zero_or_succ U) ?_ (Common.one_le_of_pos Prf.hyp0)
    have zeroBound : ((U ≐ zero)::Γ) ⊢[PRAAx] le C zero :=
      le_congr (.eqRefl _) ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)) count.wk
    exact le_lt_absurd _ zeroBound hC.wk
  exact .andI hU (le_congr (.eqRefl _) (mul_comm _ _) count)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendSelectedOriginalPlaces
