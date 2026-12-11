import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowSupplyTower
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPrincipalLevel

/-!
# The prime-window supply of the cofinal principal level, reduced to the tower statement

`PrimeRemainderCofinalPrincipalLevel.principal_norm_at_cofinal_base` has one prime-distribution
hypothesis, `allAvailable Q b W (classCount d Q b W)` at

    Q = (q·d)^(2·(fieldExponent x + 6)),   b = cofinalBase s x t,   W = windowWidth s x t,

with `q = s.leftModulus` and `d = s.twist`. This module derives that hypothesis from either of two
explicit statements, under the other hypotheses of that theorem.

* `cofinal_all_available_of_start_supply`: from `startSupply Q W E` with `13 ≤ E`, the supply of
  primes `p ≡ 1 (mod Q)` in the dyadic windows `[L, 2^W·L]` with `2^W ≤ L ≤ 2^(W^E)`.
* `cofinal_all_available_of_tower`: from a derivation of the fixed-base tower statement
  `PrimeWindowSupplyTower.towerSupply T` in the empty context, at the base `M = q·d` and the
  exponent `A = windowPower q d (nearExponent t) + 13`, provided `2^(nearExponent t · T(M, A)) ≤ x`.
  This one inequality on the cutoff `x` covers all window indices.
* `principal_norm_of_tower`: the resulting principal norm data.
* `principal_norm_above_supply_cutoff`: the same with the two largeness conditions on `x` combined
  into the single cutoff `cutoffWithSupply T s t`.

The implications are unconditional. The tower statement itself is a hypothesis of the last three
theorems and is not derived here.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSupplyCofinal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (le_of_pw_two_lt_succ lt_blog_all)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans' eq_of_dvd')
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open PrimeRemainderAdmissibleRanks (fieldExponent)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cofinal_guards nearExponent)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cofinal_modulus_bound cofinal_window_range
  cutoffWithPrincipal principal_norm_at_cofinal_base windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (classCount normData)
open PrincipalLevelModulus (progressionModulus windowPower)
open PrincipalLevelPrimeWindowScan (allAvailable)
open PrimeWindowSupplyReduction (all_available_of_start_supply startSupply)
open PrimeWindowSupplyTower (start_supply_of_tower towerSupply)

variable {Γ : List (Fm PTm 1)}

/-- The fixed base of the progression moduli: the product of the left modulus and the twist. -/
def towerBase (s : Inputs) : PTm 1 := s.leftModulus*s.twist

/-- The level of the progression modulus in the tower of `towerBase s`. -/
def towerLevel (x : PTm 1) : PTm 1 := two*(fieldExponent x+num 6)

/-- The exponent of the window width that bounds both the progression modulus and the binary
logarithm of every window endpoint. -/
def towerExponent (s : Inputs) (t : PTm 1) : PTm 1 :=
  windowPower s.leftModulus s.twist (nearExponent t)+num 13

/-- The progression modulus is the stated power of the fixed base. -/
theorem progression_modulus_eq (s : Inputs) (x : PTm 1) :
    progressionModulus s.leftModulus s.twist x = pw (towerBase s) (towerLevel x) := rfl

/-- The window width is at least any `R` whose multiple by the near exponent fits below the binary
length of the cutoff. -/
theorem width_ge (s : Inputs) (x t R : PTm 1)
    (wide : Γ ⊢[PRAAx] le (pw two (nearExponent t*R)) x) :
    Γ ⊢[PRAAx] le R (windowWidth s x t) :=
  le_trans (le_trans (amplitude_absorb R) (pw_le_pw_exp Common.one_le_two
    (Division.le_quo_of_mul_le (Common.pos_of_one_le (le_trans (Common.one_le_succ (num 62500))
      (le_add_right _ _))) (le_of_pw_two_lt_succ (lt_of_le_of_lt wide (lt_blog_all (Γ := Γ) x))))))
    (le_base_pw Common.one_le_two)

/-- The literal supply hypothesis of `principal_norm_at_cofinal_base` from the supply of primes in
dyadic windows with a free start, at the same modulus and width. -/
theorem cofinal_all_available_of_start_supply (s : Inputs) (x t E : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hE : Γ ⊢[PRAAx] le (num 13) E)
    (supply : Γ ⊢[PRAAx] startSupply (progressionModulus s.leftModulus s.twist x)
      (windowWidth s x t) E) :
    let Q := progressionModulus s.leftModulus s.twist x
    let b := cofinalBase s x t
    let W := windowWidth s x t
    Γ ⊢[PRAAx] allAvailable Q b W (classCount s.twist Q b W) :=
  let Q := progressionModulus s.leftModulus s.twist x
  let b := cofinalBase s x t; let W := windowWidth s x t; let H := classCount s.twist Q b W
  let hW : Γ ⊢[PRAAx] le one W := pw_one_le (le_trans (Common.one_le_succ (num 62500))
    (cofinal_guards s x t (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large))).andE₂.andE₂.andE₂.andE₂.andE₂.andE₁) two
  all_available_of_start_supply Q b W H E
    (cofinal_window_range s x t zero srcF srcG large sixteen twistDivides (zero_le H)).andE₁
    (le_trans (cofinal_window_range s x t H srcF srcG large sixteen twistDivides (le_refl H)).andE₂
      (pw_le_pw_exp Common.one_le_two (pw_le_pw_exp hW hE)))
    supply

/-- The literal supply hypothesis of `principal_norm_at_cofinal_base` from the fixed-base tower
statement with threshold `T`. The inequality `wide` on the cutoff is the only additional
largeness condition; it does not depend on the window index. -/
theorem cofinal_all_available_of_tower (T : PTm 2)
    (tower : ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T)
    (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (wide : Γ ⊢[PRAAx]
      le (pw two (nearExponent t*inst2 T (towerBase s) (towerExponent s t))) x) :
    let Q := progressionModulus s.leftModulus s.twist x
    let b := cofinalBase s x t
    let W := windowWidth s x t
    Γ ⊢[PRAAx] allAvailable Q b W (classCount s.twist Q b W) :=
  let q := s.leftModulus; let d := s.twist; let M := towerBase s; let A := towerExponent s t
  let floor := le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  let hW : Γ ⊢[PRAAx] le one (windowWidth s x t) :=
    pw_one_le (le_trans (Common.one_le_succ (num 62500))
      (cofinal_guards s x t floor).andE₂.andE₂.andE₂.andE₂.andE₂.andE₁) two
  let h4 := Common.pos_of_one_le (Common.one_le_mul (Γ := Γ) two two Common.one_le_two Common.one_le_two)
  cofinal_all_available_of_start_supply s x t A srcF srcG large sixteen twistDivides (le_add_left _ _)
    (start_supply_of_tower T tower M A (towerLevel x) (windowWidth s x t)
      (Common.one_le_mul q d srcF.andE₁ (le_trans Common.one_le_two srcF.andE₂.andE₁.andE₁))
      (dvd_of_eq' h4 ((congrMul (eq_of_dvd' h4 (dvd_trans' h4 (Common.succ_pos (num 15))
        (dvd_of_eq' h4 (show Γ ⊢[PRAAx] num 16 ≐ (two*two)*(two*two) by ipra_ring)) sixteen))
        (.eqRefl d)).eqTrans (mul_assoc _ _ _)))
      (le_congr (Common.mul_one_right two) (.eqRefl _)
        (mul_le_mul_left two (le_trans (Common.one_le_succ (num 5)) (le_add_left _ _))))
      (le_trans (cofinal_modulus_bound s x t floor) (pw_le_pw_exp hW (le_add_right _ _)))
      (width_ge s x t _ wide))

/-- The principal norm data at the cofinal base from the fixed-base tower statement: the
prime-distribution hypothesis of `principal_norm_at_cofinal_base` is replaced by the tower
statement and one inequality on the cutoff. -/
theorem principal_norm_of_tower (T : PTm 2)
    (tower : ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T)
    (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (wide : Γ ⊢[PRAAx]
      le (pw two (nearExponent t*inst2 T (towerBase s) (towerExponent s t))) x) :
    Γ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t) :=
  principal_norm_at_cofinal_base s x t srcF srcG large sixteen twistDivides
    (cofinal_all_available_of_tower T tower s x t srcF srcG large sixteen twistDivides wide)

/-- The cutoff floor of the principal level, enlarged by the threshold of the tower statement at
the base `towerBase s` and the exponent `towerExponent s t`. It is a term in the inputs and the
requested exponent `t` only. -/
def cutoffWithSupply (T : PTm 2) (s : Inputs) (t : PTm 1) : PTm 1 :=
  cutoffWithPrincipal s t+pw two (nearExponent t*inst2 T (towerBase s) (towerExponent s t))

/-- Above the single cutoff `cutoffWithSupply T s t`, the fixed-base tower statement with
threshold `T` gives the principal norm data at the cofinal base, with no further
prime-distribution hypothesis. -/
theorem principal_norm_above_supply_cutoff (T : PTm 2)
    (tower : ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T)
    (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply T s t) x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) :
    Γ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t) :=
  principal_norm_of_tower T tower s x t srcF srcG (le_trans (le_add_right _ _) large)
    sixteen twistDivides (le_trans (le_add_left _ _) large)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSupplyCofinal
