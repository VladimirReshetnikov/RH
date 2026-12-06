import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendOddSparsePlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendTriadicGenerator

/-! Exclude the literal two signed ratios on the original finite
place list for every prime in range. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendSparsePlaces

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open BehrendOriginalPlaces (l0 q1 radix placeList)
open BehrendDigitShell (shellCount)
open BehrendSignedPlaceRatio (signedRatio primeComplement)
open BehrendOriginalSparsityRatios (prime_two_power_one triadic_modulus_power)
open BehrendTriadicGenerator (four_power_lower)
open BehrendOddSparsePlaces (odd_prime_sparse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For the prime two, the first signed ratio is already impossible. -/
theorem prime_two_sparse (i N H q0 d s r t : PTm n)
    (qPos : Γ ⊢[PRAAx] q0 ≐ succ (pred q0)) (fourDiv : Γ ⊢[PRAAx] dvd (two*two) q0)
    (hi : Γ ⊢[PRAAx] le one i) (hiUpper : Γ ⊢[PRAAx] lt i (l0 d))
    (hr : Γ ⊢[PRAAx] lt r (shellCount N H)) (ht : Γ ⊢[PRAAx] lt t (shellCount N H)) :
    let P := placeList N H q0 d s
    let D := primeComplement two (q1 q0 d s)
    Γ ⊢[PRAAx] neg (signedRatio two i (entry P r) (entry P t) D) := by
  intro P D
  refine .impI ?_
  let Δ := signedRatio two i (entry P r) (entry P t) D :: Γ
  have power := prime_two_power_one i N H q0 d s r t qPos.wk fourDiv.wk hr.wk ht.wk Prf.hyp0
  have read : Δ ⊢[PRAAx] BehrendOriginalPlaces.coefficient d ≐ BehrendTriadicGenerator.level d :=
    (triadic_modulus_power (Γ := Γ) d).wk.eqTrans (BehrendTriadicGenerator.level_power d).eqSymm
  have actual := (congrAp2 remF (.eqRefl _) read.eqSymm).eqTrans
    (power.eqTrans (congrAp2 remF (.eqRefl one) read))
  exact le_lt_absurd _ (four_power_lower d i hi.wk actual) hiUpper.wk

private theorem complement_congr (q Q q' : PTm n) (eq : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] primeComplement q Q ≐ primeComplement q' Q := by
  simpa [inst2,primeComplement,LeanProofs.IPRA.AnalyticNumberTheory.Valuation.val] using
    congrInst2 (primeComplement (var 0) (var 1) : PTm 2) eq (.eqRefl Q)

private theorem ratio_congr_prime (ℓ ℓ' i x y Q : PTm n) (pEq : Γ ⊢[PRAAx] ℓ ≐ ℓ')
    (src : Γ ⊢[PRAAx] signedRatio ℓ i x y (primeComplement ℓ Q)) :
    Γ ⊢[PRAAx] signedRatio ℓ' i x y (primeComplement ℓ' Q) := by
  have d := complement_congr ℓ Q ℓ' pEq
  have p := congrMul (congrPw pEq (.eqRefl i)) (.eqRefl x)
  refine .orE src (.orI₁ ?_) (.orI₂ ?_)
  · exact (congrAp2 remF (.eqRefl y) d).wk.eqSymm.eqTrans
      (Prf.hyp0.eqTrans (congrAp2 remF p d).wk)
  · exact (congrAp2 remF (congrAdd (.eqRefl y) p) d).wk.eqSymm.eqTrans Prf.hyp0

/-- The finite list from the original fixed-place construction is
sparse for every prime in the required range. All three mark
positions are from that same computed list. -/
theorem prime_sparse (ℓ L i j N H q0 d s r t v : PTm n)
    (ellPrime : Γ ⊢[PRAAx] prime ℓ) (ellBound : Γ ⊢[PRAAx] le ℓ L)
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
  refine .orE (eq_or_ne ℓ two) ?_ ?_
  · let Δ := (ℓ ≐ two) :: Γ
    have eq : Δ ⊢[PRAAx] ℓ ≐ two := Prf.hyp0
    have twoImpossible := prime_two_sparse (Γ := Δ) i N H q0 d s r t qPos.wk fourDiv.wk hi.wk
      (lt_of_lt_of_le hij.wk (le_of_lt hj.wk)) hr.wk ht.wk
    refine .impI ?_
    let both := signedRatio ℓ i (entry P r) (entry P t) D ⋏ signedRatio ℓ j (entry P r) (entry P v) D
    have hh : both :: Δ ⊢[PRAAx] both := Prf.hyp0
    exact .impE twoImpossible.wk (ratio_congr_prime ℓ two i (entry P r) (entry P t) (q1 q0 d s) eq.wk hh.andE₁)
  · let Δ := neg (ℓ ≐ two) :: Γ
    have neq : Δ ⊢[PRAAx] neg (ℓ ≐ two) := Prf.hyp0
    have odd : Δ ⊢[PRAAx] neg (dvd two ℓ) :=
      .impI (.impE neq.wk ((prime_eq_of_dvd ellPrime.wk.wk (le_refl two) Prf.hyp0).eqSymm))
    exact odd_prime_sparse ℓ L i j N H q0 d s r t v ellPrime.andE₁.wk ellBound.wk odd
      qPos.wk fourDiv.wk hH.wk hi.wk hij.wk hj.wk room.wk size.wk hr.wk ht.wk hv.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendSparsePlaces
