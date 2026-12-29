import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkPrincipal
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerModulusReduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimeRankWindow
import IPRADerivations.Foundations.PowerTactics

/-! # A suitable principal level prime at the prime auxiliary rank

Read both bases from the same class collision as the principal norm.
The progression modulus retains the dyadic precision needed to select
one of these bases after the residue characteristic is specified. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelPrimeRank

open_ipra
open BertrandRank (primeRank)
open ModularArithmetic.GeometricResidues (suitable prime_rank_base)
open PrimeRemainderAdmissibleRanks (nearRank fieldExponent admissible_rank_bounds)
open PrincipalLevelComputedNorm (normData principal_product_bounds)
open PrincipalLevelModulus (progressionModulus)
open SpreadLinkPrincipal (first second)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem field_lower (x : PTm n) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le (pw x (num 11)) (pw two (fieldExponent x)) := by
  let m := nearRank x
  have h := admissible_rank_bounds x hx
  have eq : Γ ⊢[PRAAx] pw (m*m) (num 11) ≐ pw m (num 22) := by ipra_pow_eq
  exact le_congr (.eqRefl _) (eq.eqTrans h.andE₂.andE₂.andE₂.andE₂.eqSymm)
    (pw_le_pw _ h.andE₁)

theorem residue (q d x u : PTm n) (hx : Γ ⊢[PRAAx] le two x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) q)
    (read : Γ ⊢[PRAAx] rem u (progressionModulus q d x) ≐ one) :
    let s := fieldExponent x
    Γ ⊢[PRAAx] rem u (pw two (two*s+s)) ≐ one := by
  intro s
  have base : Γ ⊢[PRAAx] dvd (pw two (num 4)) (q*d) :=
    dvd_congr_left (pw_numeral 2 4).eqSymm (dvd_mul_all d sixteen)
  have pos := le_trans Common.one_le_two hx
  have room : Γ ⊢[PRAAx] le two (pw x (num 11)) :=
    le_trans hx (le_congr (pw_one x) (.eqRefl _) (pw_le_pw_exp pos (by ipra_le!)))
  have small : Γ ⊢[PRAAx] le two (pw two (two*s+s)) :=
    le_trans room (le_trans (field_lower x pos) (pw_le_pw_exp Common.one_le_two (le_add_left _ _)))
  have size : Γ ⊢[PRAAx] le (two*s+s) (num 4*(two*(s+num 6))) := by ipra_le!
  exact ModularArithmetic.PowerModulusReduction.residue base size small read

theorem choose (q d x b W ℓ : PTm n) (hx : Γ ⊢[PRAAx] le (num 66) x)
    (hb : Γ ⊢[PRAAx] le b (pw two x)) (sixteen : Γ ⊢[PRAAx] dvd (num 16) q)
    (hℓ : Γ ⊢[PRAAx] le two ℓ)
    (data : Γ ⊢[PRAAx] normData d (progressionModulus q d x) b W) :
    let Q := progressionModulus q d x
    Γ ⊢[PRAAx] suitable (first d Q b W) (primeRank x) ℓ ⋎ suitable (second d Q b W) (primeRank x) ℓ := by
  intro Q
  let a := first d Q b W
  let c := second d Q b W
  have ha : Γ ⊢[PRAAx] Primes.prime a := prime_of_test data.andE₂.andE₁.andE₁
  have hc : Γ ⊢[PRAAx] Primes.prime c := prime_of_test data.andE₂.andE₂.andE₁.andE₁
  have pair : Γ ⊢[PRAAx] le (a*c) (pw b (num 22)) := (principal_product_bounds d Q b W data).andE₂
  have bound : Γ ⊢[PRAAx] le c (pw two (num 22*x)) := by
    have low := le_congr (one_mul c) (.eqRefl _) (mul_le_mul_right c (le_trans Common.one_le_two ha.andE₁))
    have eq : Γ ⊢[PRAAx] pw (pw two x) (num 22) ≐ pw two (num 22*x) := by ipra_pow_eq
    exact le_trans low (le_trans pair (le_congr (.eqRefl _) eq (pw_le_pw (num 22) hb)))
  have hx₂ : Γ ⊢[PRAAx] le two x := le_trans (by ipra_le!) hx
  exact prime_rank_base hx (field_lower x (le_trans Common.one_le_two hx₂)) hℓ
    data.andE₁ hc.andE₁ bound (residue q d x a hx₂ sixteen data.andE₂.andE₁.andE₂)
    (residue q d x c hx₂ sixteen data.andE₂.andE₂.andE₁.andE₂)

#print axioms choose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelPrimeRank
