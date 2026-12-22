import IPRADerivations.Combinatorics.Behrend.BehrendShellPlaces

/-! # Signed ratios between places on a Behrend shell

The selected places represent negatives of powers of a unit. Squaring
a ratio removes its sign. On a divisor coprime to `ℓ` this gives the
congruences between powers used by the shell sparsity argument. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Combinatorics.BehrendSignedPlaceRatio

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (dvd_primeComplement)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open BehrendPlaceCongruence (squareRatio selected_place_codes_equal self_square_ratio)
open BehrendShellPlaces (representative representative_balance places place_at)
open BehrendDigitShell (shellCount)
open BehrendShellExponents (exponents indices index_at exponent_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.AnalyticNumberTheory.Valuation (primeComplement divides_prime_complement)
export LeanProofs.IPRA.Combinatorics.BehrendPlaceCongruence
  (signedRatio square_signed_ratio reduce_signed_ratio)

private theorem square_reduced_place (g e Q M : PTm n)
    (qPos : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (mPos : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (divides : Γ ⊢[PRAAx] dvd M Q) :
    Γ ⊢[PRAAx] rem (pw (representative g e Q) two) M ≐ rem (pw g (two*e)) M := by
  have reduced := rem_rem_of_dvd (x := pw g e) divides
  have sum := dvd_congr (representative_balance g e Q qPos).eqSymm divides
  ipra_rw [Common.pw_two, Common.pw_double]
  exact (rem_square_of_dvd_add sum).eqTrans (rem_mul_congr_both mPos reduced reduced)

/-- A signed ratio between places gives a congruence between squared
generator powers modulo every divisor of `Q` coprime to `ℓ`. -/
theorem squared_place_ratio (ℓ i N H B g Q M r t : PTm n)
    (ℓLarge : Γ ⊢[PRAAx] le two ℓ)
    (qPos : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (mPos : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (divides : Γ ⊢[PRAAx] dvd M Q) (cop : Γ ⊢[PRAAx] gcd M ℓ ≐ one)
    (hr : Γ ⊢[PRAAx] lt r (BehrendDigitShell.shellCount N H))
    (ht : Γ ⊢[PRAAx] lt t (BehrendDigitShell.shellCount N H))
    (ratio : Γ ⊢[PRAAx] signedRatio ℓ i (entry (places N H B g Q) r)
      (entry (places N H B g Q) t) (primeComplement ℓ Q)) :
    Γ ⊢[PRAAx] squareRatio g ℓ i (entry (BehrendShellExponents.exponents N H B) r)
      (entry (BehrendShellExponents.exponents N H B) t) M := by
  have divD := dvd_primeComplement ℓLarge divides cop
  have sign := reduce_signed_ratio ℓ i _ _ _ M divD ratio
  have eq := square_signed_ratio ℓ i _ _ M mPos sign
  ipra_rw [place_at N H B g Q r hr, place_at N H B g Q t ht] at eq
  have left := square_reduced_place g (entry (exponents N H B) t) Q M qPos mPos divides
  have right := square_reduced_place g (entry (exponents N H B) r) Q M qPos mPos divides
  exact left.eqSymm.eqTrans (eq.eqTrans (rem_mul_congr_both mPos (.eqRefl _) right))

/-- Under the shell's order and weight bounds, two signed ratios
force the first two selected exponents to agree. -/
theorem equal_exponents_of_signed_ratios (ℓ a i N H L g Q M order r t v : PTm n)
    (ℓLarge : Γ ⊢[PRAAx] le two ℓ) (qPos : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (mPos : Γ ⊢[PRAAx] M ≐ succ (pred M)) (divides : Γ ⊢[PRAAx] dvd M Q)
    (ellCop : Γ ⊢[PRAAx] gcd M ℓ ≐ one) (gCop : Γ ⊢[PRAAx] gcd g M ≐ one)
    (hOrder : Γ ⊢[PRAAx] ord g M ≐ order) (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] le one (two*a)) (hi : Γ ⊢[PRAAx] le one (two*i))
    (weights : Γ ⊢[PRAAx] le (two*a+two*i) L)
    (room : Γ ⊢[PRAAx] le (pw (L*H) N) order)
    (hr : Γ ⊢[PRAAx] lt r (shellCount N H)) (ht : Γ ⊢[PRAAx] lt t (shellCount N H))
    (hv : Γ ⊢[PRAAx] lt v (shellCount N H))
    (first : Γ ⊢[PRAAx] signedRatio ℓ i
      (entry (places N H (L*H) g Q) r) (entry (places N H (L*H) g Q) t) (primeComplement ℓ Q))
    (second : Γ ⊢[PRAAx] signedRatio ℓ (a+i)
      (entry (places N H (L*H) g Q) r) (entry (places N H (L*H) g Q) v) (primeComplement ℓ Q)) :
    Γ ⊢[PRAAx] entry (exponents N H (L*H)) r ≐ entry (exponents N H (L*H)) t := by
  let B := L*H
  let x := entry (indices N H) r
  let y := entry (indices N H) t
  let z := entry (indices N H) v
  have xAt := exponent_at N H B r hr
  have yAt := exponent_at N H B t ht
  have zAt := exponent_at N H B v hv
  have xMem := index_at N H r hr
  have yMem := index_at N H t ht
  have zMem := index_at N H v hv
  have firstSquare := squared_place_ratio ℓ i N H B g Q M r t ℓLarge qPos mPos divides ellCop hr ht first
  have secondSquare := squared_place_ratio ℓ (a+i) N H B g Q M r v ℓLarge qPos mPos divides ellCop hr hv second
  unfold squareRatio at firstSquare secondSquare
  ipra_rw [xAt, yAt] at firstSquare
  ipra_rw [xAt, zAt] at secondSquare
  have eqs := selected_place_codes_equal g ℓ a i M N H L order x y z
    mPos gCop hOrder hH ha hi weights room xMem.andE₁ yMem.andE₁ zMem.andE₁
    xMem.andE₂ yMem.andE₂ zMem.andE₂ firstSquare secondSquare
  ipra_rw [xAt, yAt, eqs.andE₁]

/-- Once the two exponents agree, the same signed ratio forces a
trivial prime power at any coprime divisor of the full modulus. -/
theorem repeated_exponent_prime_power (ℓ i N H B g Q M r t : PTm n)
    (ℓLarge : Γ ⊢[PRAAx] le two ℓ) (qPos : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (mPos : Γ ⊢[PRAAx] M ≐ succ (pred M)) (divides : Γ ⊢[PRAAx] dvd M Q)
    (ellCop : Γ ⊢[PRAAx] gcd M ℓ ≐ one) (gCop : Γ ⊢[PRAAx] gcd g M ≐ one)
    (hr : Γ ⊢[PRAAx] lt r (shellCount N H)) (ht : Γ ⊢[PRAAx] lt t (shellCount N H))
    (same : Γ ⊢[PRAAx] entry (exponents N H B) r ≐ entry (exponents N H B) t)
    (ratio : Γ ⊢[PRAAx] signedRatio ℓ i
      (entry (places N H B g Q) r) (entry (places N H B g Q) t) (primeComplement ℓ Q)) :
    Γ ⊢[PRAAx] rem (pw ℓ (two*i)) M ≐ rem one M := by
  let e := entry (exponents N H B) r
  have eq := squared_place_ratio ℓ i N H B g Q M r t ℓLarge qPos mPos divides ellCop hr ht ratio
  unfold squareRatio at eq
  ipra_rw [← same] at eq
  exact self_square_ratio g ℓ i e M mPos gCop eq

end LeanProofs.IPRA.Combinatorics.BehrendSignedPlaceRatio

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendSignedPlaceRatio
export LeanProofs.IPRA.AnalyticNumberTheory.Valuation (primeComplement divides_prime_complement)
export LeanProofs.IPRA.Combinatorics.BehrendPlaceCongruence
  (signedRatio square_signed_ratio reduce_signed_ratio)
export LeanProofs.IPRA.Combinatorics.BehrendSignedPlaceRatio
  (squared_place_ratio equal_exponents_of_signed_ratios repeated_exponent_prime_power)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendSignedPlaceRatio
