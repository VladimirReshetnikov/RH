import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPlaces
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiPower
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! All infinite places of the original field contribute to the
final level's logarithmic average. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelPlaceCount

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiPower (phi_mul_pow_at)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open BehrendOriginalPlaces (coefficient l0 place_list_length)
open BehrendSelectedOriginalPlaces (selectedPlaces selected_place_ratio_fourth)
open LeanProofs.IPRA.Combinatorics.BehrendShellScale (side selected_shell_upper)
open CenteredGeometricPrimeModelGuard (totient_positive)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (fieldExponent placePeriod placePeriodExponent)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces field_fit fixedPlaces radix_room totalPlaceCount width)
open PrimeRemainderPairedSourceConfiguration (Inputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem tower_positive (e s : PTm n) :
    Γ ⊢[PRAAx] le one (coefficient e*pw two s) :=
  by ipra_pos using [coefficient, l0]

/-- The tower degree divides the given conductor power when the
exponent covers both of its prime power factors. -/
theorem tower_dvd_power (q e s J : PTm n)
    (six : Γ ⊢[PRAAx] dvd (num 6) q)
    (h₃ : Γ ⊢[PRAAx] le (succ e) J) (h₂ : Γ ⊢[PRAAx] le s J) :
    Γ ⊢[PRAAx] dvd (coefficient e*pw two s) (pw q J) := by
  have three : Γ ⊢[PRAAx] dvd (coefficient e) (pw (num 3) J) :=
    dvd_congr_left ((pw_succ (num 3) e).eqTrans (mul_comm _ _)) (Common.pw_dvd_of_le _ h₃)
  have split : Γ ⊢[PRAAx] pw (num 6) J ≐ pw (num 3) J*pw two J :=
    (congrAp2 powF (.eqRefl J) (by ipra_ring)).eqTrans (pw_mul_bases _ _ _)
  exact dvd_trans_all (dvd_mul_pair three (Common.pw_dvd_of_le two h₂))
    (dvd_congr_left split (Common.pw_dvd_of_dvd J six))

/-- The full number of infinite places is the totient of the actual
cyclotomic conductor. -/
def fullCount (q x : PTm n) : PTm n := phi (conductor q x)

theorem full_count_eq (q x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (six : Γ ⊢[PRAAx] dvd (num 6) q) :
    Γ ⊢[PRAAx] fullCount q x ≐ (coefficient (placePeriodExponent (fieldExponent x))*pw two (fieldExponent x))*phi q := by
  let s := fieldExponent x
  let e := placePeriodExponent s
  have hT := Common.pos_of_one_le (tower_positive (Γ := Γ) e s)
  have divides := tower_dvd_power q e s (succ e+s) six (le_add_right _ _) (le_add_left _ _)
  exact phi_mul_pow_at (Common.pos_of_one_le hq) hT divides

theorem tower_le_full_count (q x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (six : Γ ⊢[PRAAx] dvd (num 6) q) :
    Γ ⊢[PRAAx] le (coefficient (placePeriodExponent (fieldExponent x))*pw two (fieldExponent x)) (fullCount q x) :=
  le_congr (Common.mul_one_right _ ) (full_count_eq q x hq six).eqSymm
    (mul_le_mul_left _ (totient_positive q hq))

/-- The actual marked shell has no more positions than the binary
tower factor, since the entire box fits even after scaling by `W`. -/
theorem marked_count_le_binary_order (D W q s : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hW : Γ ⊢[PRAAx] le one W)
    (lo : Γ ⊢[PRAAx] le W (pw two s)) (hi : Γ ⊢[PRAAx] le (pw two s) (pw W D))
    (room : Γ ⊢[PRAAx] le (pw (two*placePeriod s) D) W) :
    Γ ⊢[PRAAx] le (length (selectedPlaces D W q s)) (pw two s) := by
  let _ := room
  let H := side (pw two s) D W
  have fit := selected_shell_upper (pw two s) D W hW hD lo hi
  exact le_congr (place_list_length D H q (placePeriodExponent s) s).eqSymm (.eqRefl _)
    (le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hW)) fit)

variable {Δ : List (Fm PTm 1)}

/-- The selected list is nonempty and accounts for at least a `W⁻⁴` fraction
of the tower degree at the cofinal scale `W`. -/
theorem cofinal_place_bounds (s : Inputs) (x t : PTm 1)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let u := length (fixedPlaces s x t)
    let c := totalPlaceCount x
    let W := (atNear s x t).geometry.scale
    Δ ⊢[PRAAx] le one u ⋏ le u c ⋏ le c (u*pw W (num 4)) := by
  intro u c W
  let R := fieldExponent x
  ipra_rcases field_fit s x t (le_trans (le_add_right _ _) large) as ⟨hW,hD,lo,hi⟩
  have room := radix_room s x t large
  have ratio := selected_place_ratio_fourth (width t) W s.leftModulus R hD lo hi room
  have marked := marked_count_le_binary_order (width t) W s.leftModulus R hD hW lo hi room
  have factor : Δ ⊢[PRAAx] le one (coefficient (placePeriodExponent R)) := by ipra_pos using [coefficient,l0]
  have tower : Δ ⊢[PRAAx] le (pw two R) c :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ factor)
  exact .andI ratio.andE₁ (.andI (le_trans marked tower) ratio.andE₂)

/-- The remaining totient factor costs at most one more power of `W`. -/
theorem cofinal_full_count_bound (s : Inputs) (x t : PTm 1)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Δ ⊢[PRAAx] le one s.leftModulus) (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus) :
    let W := (atNear s x t).geometry.scale
    Δ ⊢[PRAAx] le (fullCount s.leftModulus x) (length (fixedPlaces s x t)*pw W (num 5)) := by
  intro W
  have cost := (cofinal_guards s x t (le_trans (le_add_right _ _) large)).andE₂.andE₂.andE₁
  have hφ : Δ ⊢[PRAAx] le (phi s.leftModulus) W := by ipra_le! with [cost] using [W]
  exact le_congr (full_count_eq _ _ hq six).eqSymm
    ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (pw_succ W (num 4)).eqSymm))
    (Common.mul_le_mul (cofinal_place_bounds s x t large).andE₂.andE₂ hφ)

/-- The cofinal marked weights are a sublist of the full number
used by the logarithmic mean of the final level. -/
theorem cofinal_count_bounds (s : Inputs) (x t : PTm 1)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Δ ⊢[PRAAx] le one s.leftModulus)
    (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus) :
    let u := length (fixedPlaces s x t)
    let f := fullCount s.leftModulus x
    Δ ⊢[PRAAx] le one f ⋏ le u f := by
  intro u f
  have counts := cofinal_place_bounds s x t large
  have fit := le_trans counts.andE₂.andE₁ (tower_le_full_count s.leftModulus x hq six)
  exact .andI (le_trans counts.andE₁ fit) fit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelPlaceCount
