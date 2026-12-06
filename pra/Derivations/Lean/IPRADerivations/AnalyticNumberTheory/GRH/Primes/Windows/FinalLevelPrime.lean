import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelModulus
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrincipalLevelPrimeWindowScan
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.PrimeReading

/-! Compute the final level prime and its integral norm certificate
when its integer interval is supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelPrime

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (prime_of_test)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans')
open PrincipalLevelModulus (progressionModulus progression_guards)
open PrincipalLevelPrimeWindowScan (intervalAvailable intervalRow selectInterval select_interval_spec)
open PrincipalLevelSplitRoot (betaReal betaImag beta_coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Produce the actual prime and a sum of squares in the exact
source progression at the computed field exponent. -/
theorem final_level_of_interval (q d x lo hi : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) q)
    (supply : Γ ⊢[PRAAx] intervalAvailable (progressionModulus q d x) lo hi) :
    let Q := progressionModulus q d x
    let p := selectInterval Q lo hi
    Γ ⊢[PRAAx] intervalRow p Q lo hi ⋏ (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) := by
  intro Q p
  let four : PTm n := two*two
  have h4 : Γ ⊢[PRAAx] le one four := Common.one_le_mul two two Common.one_le_two Common.one_le_two
  have h4Pos := Common.pos_of_one_le h4
  have hOrig : Γ ⊢[PRAAx] num 18480 ≐ succ (pred (num 18480)) := Common.succ_pos (num 18479)
  have origFour : Γ ⊢[PRAAx] num 18480 ≐ four*num 4620 := by dsimp only [four]; ipra_ring
  have qFour := dvd_trans' h4Pos hOrig (dvd_of_eq' h4Pos origFour) orig
  have guard := progression_guards q d x hq hd qFour
  have fourDiv : Γ ⊢[PRAAx] dvd four Q :=
    dvd_trans' h4Pos (Common.pos_of_one_le (Common.one_le_mul four d h4 hd))
      (dvd_of_eq' h4Pos (Prf.eqRefl (four*d))) guard.andE₂
  have row := select_interval_spec Q lo hi supply
  exact .andI row (beta_coordinates p Q (prime_of_test row.andE₁)
    (Common.pos_of_one_le guard.andE₁) fourDiv row.andE₂.andE₁)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelPrime
