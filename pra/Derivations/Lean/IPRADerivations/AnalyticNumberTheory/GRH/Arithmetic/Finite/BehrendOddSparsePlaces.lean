import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendOriginalSparsityRatios
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendOddPrimePowerBound

/-! Exclude the original pair of ratios for each odd prime in the
fixed-place range. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendOddSparsePlaces

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open BehrendOriginalPlaces (l0 q1 radix placeList)
open BehrendDigitShell (shellCount)
open BehrendSignedPlaceRatio (signedRatio primeComplement)
open BehrendOriginalSparsityRatios (odd_prime_power_one)
open BehrendOddPrimePowerBound (short_even_power_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual fixed-place list excludes the two signed ratios at
the original offsets for every odd prime up to the window bound. -/
theorem odd_prime_sparse (ℓ L i j N H q0 d s r t v : PTm n)
    (ℓLarge : Γ ⊢[PRAAx] le two ℓ) (ellBound : Γ ⊢[PRAAx] le ℓ L)
    (odd : Γ ⊢[PRAAx] neg (dvd two ℓ))
    (qPos : Γ ⊢[PRAAx] q0 ≐ succ (pred q0)) (fourDiv : Γ ⊢[PRAAx] dvd (two*two) q0)
    (hH : Γ ⊢[PRAAx] le one H)
    (hi : Γ ⊢[PRAAx] le one i) (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (l0 d))
    (room : Γ ⊢[PRAAx] le (pw (radix H d) N) (pw two s))
    (size : Γ ⊢[PRAAx] lt ((two*l0 d)*(L+one)) (pw two s))
    (hr : Γ ⊢[PRAAx] lt r (shellCount N H)) (ht : Γ ⊢[PRAAx] lt t (shellCount N H))
    (hv : Γ ⊢[PRAAx] lt v (shellCount N H)) :
    let P := placeList N H q0 d s
    let D := primeComplement ℓ (q1 q0 d s)
    Γ ⊢[PRAAx] neg (signedRatio ℓ i (entry P r) (entry P t) D ⋏
      signedRatio ℓ j (entry P r) (entry P v) D) := by
  intro P D
  have eBound := le_of_lt (lt_of_lt_of_le hij (le_of_lt hj))
  have double : Γ ⊢[PRAAx] le (l0 d) (two*l0 d) :=
    le_congr (one_mul (l0 d)) (.eqRefl _) (Common.mul_le_mul Common.one_le_two (le_refl _))
  have upper : Γ ⊢[PRAAx] le ((ℓ+one)*i) ((two*l0 d)*(L+one)) :=
    le_congr (.eqRefl _) (mul_comm _ _)
      (Common.mul_le_mul (add_le_add₂ ellBound (le_refl one)) (le_trans eBound double))
  refine .impI ?_
  let both := signedRatio ℓ i (entry P r) (entry P t) D ⋏ signedRatio ℓ j (entry P r) (entry P v) D
  have hh : both :: Γ ⊢[PRAAx] both := Prf.hyp0
  have pow := odd_prime_power_one ℓ i j N H q0 d s r t v ℓLarge.wk odd.wk
    qPos.wk fourDiv.wk hH.wk hi.wk hij.wk hj.wk room.wk hr.wk ht.wk hv.wk hh.andE₁ hh.andE₂
  exact le_lt_absurd _ (le_trans (short_even_power_bound ℓ i s ℓLarge.wk odd.wk hi.wk pow) upper.wk) size.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendOddSparsePlaces
