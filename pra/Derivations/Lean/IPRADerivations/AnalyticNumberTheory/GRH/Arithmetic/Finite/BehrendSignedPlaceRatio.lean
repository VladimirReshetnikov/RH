import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendOriginalPlaces
import IPRADerivations.Combinatorics.Behrend.BehrendPlaceCongruence
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-! Square either sign in the original place ratio and reduce it to
the generator power comparison on a coprime divisor of the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendSignedPlaceRatio

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open BehrendPlaceCongruence (squareRatio selected_place_codes_equal self_square_ratio)
open BehrendShellPlaces (representative representative_balance places)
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

private theorem move_ratio_inputs (ℓ i x x' y y' M : PTm n)
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y')
    (relation : Γ ⊢[PRAAx] signedRatio ℓ i x y M) : Γ ⊢[PRAAx] signedRatio ℓ i x' y' M := by
  unfold signedRatio at relation ⊢
  ipra_rw [hx, hy] at relation
  exact relation

/-- The actual signed ratio of two enumerated places gives the
literal squared ratio of their generator powers at every suitable
coprime divisor. -/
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
  let D := primeComplement ℓ Q
  let a := entry (BehrendShellExponents.exponents N H B) r
  let b := entry (BehrendShellExponents.exponents N H B) t
  let x := representative g a Q
  let y := representative g b Q
  have divD := divides_prime_complement ℓ Q M ℓLarge mPos divides cop
  have read₁ := BehrendShellPlaces.place_at N H B g Q r hr
  have read₂ := BehrendShellPlaces.place_at N H B g Q t ht
  have sign := reduce_signed_ratio ℓ i x y D M divD (move_ratio_inputs ℓ i _ _ _ _ D read₁ read₂ ratio)
  have eq := square_signed_ratio ℓ i x y M mPos sign
  have left := square_reduced_place g b Q M qPos mPos divides
  have right := square_reduced_place g a Q M qPos mPos divides
  exact left.eqSymm.eqTrans (eq.eqTrans (rem_mul_congr_both mPos (.eqRefl _) right))

private theorem move_square_inputs (g ℓ i x x' y y' M : PTm n)
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y')
    (ratio : Γ ⊢[PRAAx] squareRatio g ℓ i x y M) : Γ ⊢[PRAAx] squareRatio g ℓ i x' y' M := by
  unfold squareRatio at ratio ⊢
  ipra_rw [hx, hy] at ratio
  exact ratio

/-- Two original signed place ratios force the exponents of the
first and second places to agree. -/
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
  have rOne := move_square_inputs g ℓ i _ _ _ _ M xAt yAt firstSquare
  have rTwo := move_square_inputs g ℓ (a+i) _ _ _ _ M xAt zAt secondSquare
  have eqs := selected_place_codes_equal g ℓ a i M N H L order x y z
    mPos gCop hOrder hH ha hi weights room xMem.andE₁ yMem.andE₁ zMem.andE₁
    xMem.andE₂ yMem.andE₂ zMem.andE₂ rOne rTwo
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
  exact self_square_ratio g ℓ i e M mPos gCop (move_square_inputs g ℓ i _ _ _ _ M (.eqRefl e) same.eqSymm eq)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendSignedPlaceRatio
