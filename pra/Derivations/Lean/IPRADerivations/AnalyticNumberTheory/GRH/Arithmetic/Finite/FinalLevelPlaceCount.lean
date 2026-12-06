import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPlaces
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiPower

/-! All infinite places of the original field contribute to the
final level's logarithmic average. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelPlaceCount

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiPower (phi_mul_pow_at)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans' eq_of_dvd')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open BehrendOriginalPlaces (coefficient l0 place_list_length radix)
open BehrendDigitShell (boxClass shellCount shellRadius)
open BehrendSelectedOriginalPlaces (selectedPlaces selected_place_count)
open BehrendShellScale (side)
open CenteredGeometricPrimeModelGuard (totient_positive)
open FiniteLargestFiber (count_le_size)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (fieldExponent placePeriod placePeriodExponent)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces field_fit fixedPlaces radix_room totalPlaceCount width)
open PrimeRemainderPairedSourceConfiguration (Inputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem tower_positive (e s : PTm n) :
    Γ ⊢[PRAAx] le one (coefficient e*pw two s) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ two)
    (pw_one_le (Common.one_le_succ two) e)) (pw_one_le Common.one_le_two s)

/-- The tower degree divides the given conductor power when the
exponent covers both of its prime power factors. -/
theorem tower_dvd_power (q e s J : PTm n)
    (six : Γ ⊢[PRAAx] dvd (num 6) q)
    (h₃ : Γ ⊢[PRAAx] le (succ e) J) (h₂ : Γ ⊢[PRAAx] le s J) :
    Γ ⊢[PRAAx] dvd (coefficient e*pw two s) (pw q J) := by
  let r := quo q (num 6)
  let A := pw (num 3) (monus J (succ e))
  let B := pw two (monus J s)
  have qRead : Γ ⊢[PRAAx] q ≐ num 6*r := eq_of_dvd' (Common.succ_pos (num 5)) six
  have three : Γ ⊢[PRAAx] pw (num 3) J ≐ coefficient e*A := by
    refine (congrAp2 powF (eq_add_of_le h₃) (.eqRefl _)).eqTrans ((pw_add _ _ _).eqTrans ?_)
    exact congrMul ((pw_succ (num 3) e).eqTrans (mul_comm _ _)) (.eqRefl A)
  have binary : Γ ⊢[PRAAx] pw two J ≐ pw two s*B :=
    (congrAp2 powF (eq_add_of_le h₂) (.eqRefl _)).eqTrans (pw_add _ _ _)
  have sixRead : Γ ⊢[PRAAx] pw (num 6) J ≐ pw (num 3) J*pw two J :=
    (congrAp2 powF (.eqRefl J) (by ipra_ring)).eqTrans (pw_mul_bases _ _ _)
  have paid : Γ ⊢[PRAAx] pw q J ≐ (coefficient e*pw two s)*(A*B*pw r J) := by
    refine (congrAp2 powF (.eqRefl J) qRead).eqTrans ((pw_mul_bases _ _ _).eqTrans ?_)
    exact (congrMul (sixRead.eqTrans (congrMul three binary)) (.eqRefl _)).eqTrans (by ipra_ring)
  exact dvd_of_eq' (Common.pos_of_one_le (tower_positive e s)) paid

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
tower factor, by its exact count and the paid radix bound. -/
theorem marked_count_le_binary_order (D W q s : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hW : Γ ⊢[PRAAx] le one W)
    (lo : Γ ⊢[PRAAx] le W (pw two s)) (hi : Γ ⊢[PRAAx] le (pw two s) (pw W D))
    (room : Γ ⊢[PRAAx] le (pw (two*placePeriod s) D) W) :
    Γ ⊢[PRAAx] le (length (selectedPlaces D W q s)) (pw two s) := by
  let H := side (pw two s) D W
  let e := placePeriodExponent s
  have fits := (selected_place_count D W q s hD hW lo hi room).andE₂.andE₁
  have count : Γ ⊢[PRAAx] le (shellCount D H) (pw H D) :=
    count_le_size boxClass (pw H D) (pairT D H) (shellRadius D H)
  have hR : Γ ⊢[PRAAx] le H (radix H e) :=
    le_congr (one_mul H) (.eqRefl _)
      (mul_le_mul_right H (Common.one_le_mul two (l0 e) Common.one_le_two
        (pw_one_le (Common.one_le_succ two) e)))
  exact le_trans (le_congr (place_list_length D H q e s).eqSymm (.eqRefl _) count)
    (le_trans (pw_le_pw D hR) fits)

variable {Δ : List (Fm PTm 1)}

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
  let e := placePeriodExponent (fieldExponent x)
  have earlier : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have fit := field_fit s x t earlier
  have marked : Δ ⊢[PRAAx] le u (pw two (fieldExponent x)) :=
    marked_count_le_binary_order (width t) (atNear s x t).geometry.scale s.leftModulus (fieldExponent x)
      fit.andE₂.andE₁ fit.andE₁ fit.andE₂.andE₂.andE₁ fit.andE₂.andE₂.andE₂ (radix_room s x t large)
  have hT := tower_positive (Γ := Δ) e (fieldExponent x)
  have binary : Δ ⊢[PRAAx] le (pw two (fieldExponent x)) (totalPlaceCount x) :=
    le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_mul _ _
      (Common.one_le_succ two) (pw_one_le (Common.one_le_succ two) e)))
  have fLe := tower_le_full_count s.leftModulus x hq six
  exact .andI (le_trans hT fLe) (le_trans marked (le_trans binary fLe))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelPlaceCount
