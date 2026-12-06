import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendOriginalPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendPlaceCongruence

/-! Square either sign in the original place ratio and reduce it to
the generator power comparison on a coprime divisor of the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendSignedPlaceRatio

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_eq_succ_pred)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.RSA (pw_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.AnalyticNumberTheory.LocalFactor (pw_mul_base)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr rem_pow_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' gauss)
open LeanProofs.IPRA.DiophantineNumberTheory.ThueGrid (same_orient)
open BehrendPlaceCongruence (squareRatio selected_place_codes_equal self_square_ratio)
open BehrendShellPlaces (representative representative_balance places)
open BehrendDigitShell (shellCount embeddedCode)
open BehrendShellExponents (exponents indices index_at exponent_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact part of the original full marking modulus prime to
the specified prime. -/
def primeComplement (ℓ Q : PTm n) : PTm n := quo Q (pw ℓ (val ℓ Q))

/-- The original sign alternatives for the ratio of the second place
to the first, with the denominator cleared inside the residue. -/
def signedRatio (ℓ i first second D : PTm n) : Fm PTm n :=
  (rem second D ≐ rem (pw ℓ i*first) D) ⋎
    (rem (second+pw ℓ i*first) D ≐ zero)

private theorem rem_of_eq {x y M : PTm n} (eq : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] rem x M ≐ rem y M :=
  congrAp2 remF eq (.eqRefl M)

private theorem pw_two (x : PTm n) : Γ ⊢[PRAAx] pw x two ≐ x*x :=
  (pw_succ x one).eqTrans (congrMul (Common.pw_one x) (.eqRefl x))

private theorem zero_sum_square (x y M : PTm n) (mPos : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (sum : Γ ⊢[PRAAx] rem (x+y) M ≐ zero) :
    Γ ⊢[PRAAx] rem (pw x two) M ≐ rem (pw y two) M := by
  have sq := same_orient (c := zero) mPos
    ((rem_zero M).eqTrans (sum.eqSymm.eqTrans (rem_of_eq (zero_add (x+y)).eqSymm)))
  exact (rem_of_eq (pw_two x)).eqTrans (sq.eqTrans (rem_of_eq (pw_two y).eqSymm))

/-- Both sign alternatives read back the same squared modular
identity. -/
theorem square_signed_ratio (ℓ i x y M : PTm n) (mPos : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (ratio : Γ ⊢[PRAAx] signedRatio ℓ i x y M) :
    Γ ⊢[PRAAx] rem (pw y two) M ≐ rem (pw ℓ (two*i)*pw x two) M := by
  have h : Γ ⊢[PRAAx] rem (pw y two) M ≐ rem (pw (pw ℓ i*x) two) M := by
    exact .orE ratio (rem_pow_congr mPos.wk Prf.hyp0 two)
      (zero_sum_square y (pw ℓ i*x) M mPos.wk Prf.hyp0)
  have powTwice : Γ ⊢[PRAAx] pw (pw ℓ i) two ≐ pw ℓ (two*i) :=
    (pw_mul ℓ i two).eqTrans (congrPw (.eqRefl ℓ) (mul_comm i two))
  exact h.eqTrans (rem_of_eq ((pw_mul_base (pw ℓ i) x two).eqTrans
    (congrMul powTwice (.eqRefl _))))

private theorem square_reduced_place (g e Q M : PTm n)
    (qPos : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (mPos : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (divides : Γ ⊢[PRAAx] dvd M Q) :
    Γ ⊢[PRAAx] rem (pw (representative g e Q) two) M ≐ rem (pw g (two*e)) M := by
  let X := pw g e
  let R := rem X Q
  have reduced := Division.rem_rem_of_mul (x := X) mPos qPos (eq_of_dvd' mPos divides)
  have sum := (rem_of_eq (M := M) (representative_balance g e Q qPos)).eqTrans divides
  have left := zero_sum_square (representative g e Q) R M mPos sum
  exact left.eqTrans ((rem_pow_congr mPos reduced two).eqTrans
    (rem_of_eq ((pw_mul g e two).eqTrans (congrPw (.eqRefl g) (mul_comm e two)))))

/-- A coprime divisor of the full modulus remains a divisor of the
prime-complement modulus. -/
theorem divides_prime_complement (ℓ Q M : PTm n)
    (ℓLarge : Γ ⊢[PRAAx] le two ℓ)
    (mPos : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (divides : Γ ⊢[PRAAx] dvd M Q) (cop : Γ ⊢[PRAAx] gcd M ℓ ≐ one) :
    Γ ⊢[PRAAx] dvd M (primeComplement ℓ Q) := by
  let z := val ℓ Q
  let D := primeComplement ℓ Q
  have all : Γ ⊢[PRAAx] Q ≐ pw ℓ z*D := cof_eq ℓLarge
  exact gauss mPos (coprime_pow mPos cop z) (dvd_congr all divides)

private theorem reduce_signed_ratio (ℓ i x y D M : PTm n)
    (dPos : Γ ⊢[PRAAx] D ≐ succ (pred D)) (mPos : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (divides : Γ ⊢[PRAAx] dvd M D)
    (relation : Γ ⊢[PRAAx] signedRatio ℓ i x y D) : Γ ⊢[PRAAx] signedRatio ℓ i x y M := by
  have move (z : PTm n) : Γ ⊢[PRAAx] rem (rem z D) M ≐ rem z M :=
    Division.rem_rem_of_mul mPos dPos (eq_of_dvd' mPos divides)
  refine .orE relation (.orI₁ ?_) (.orI₂ ?_)
  · exact (move y).wk.eqSymm.eqTrans ((rem_of_eq Prf.hyp0).eqTrans (move (pw ℓ i*x)).wk)
  · exact (move (y+pw ℓ i*x)).wk.eqSymm.eqTrans ((rem_of_eq Prf.hyp0).eqTrans (rem_zero M))

private theorem move_ratio_inputs (ℓ i x x' y y' M : PTm n)
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y')
    (relation : Γ ⊢[PRAAx] signedRatio ℓ i x y M) : Γ ⊢[PRAAx] signedRatio ℓ i x' y' M := by
  have h := congrMul (.eqRefl (pw ℓ i)) hx
  refine .orE relation (.orI₁ ?_) (.orI₂ ?_)
  · exact (rem_of_eq hy).wk.eqSymm.eqTrans (Prf.hyp0.eqTrans (rem_of_eq h).wk)
  · exact (rem_of_eq (congrAdd hy h)).wk.eqSymm.eqTrans Prf.hyp0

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
  have dPos : Γ ⊢[PRAAx] D ≐ succ (pred D) := cof_eq_succ_pred ℓLarge qPos
  have divD := divides_prime_complement ℓ Q M ℓLarge mPos divides cop
  have read₁ := BehrendShellPlaces.place_at N H B g Q r hr
  have read₂ := BehrendShellPlaces.place_at N H B g Q t ht
  have sign := reduce_signed_ratio ℓ i x y D M dPos mPos divD (move_ratio_inputs ℓ i _ _ _ _ D read₁ read₂ ratio)
  have eq := square_signed_ratio ℓ i x y M mPos sign
  have left := square_reduced_place g b Q M qPos mPos divides
  have right := square_reduced_place g a Q M qPos mPos divides
  have weight := rem_mul_right_congr (pw ℓ (two*i)) mPos right
  have swapped := (rem_of_eq (mul_comm (pw ℓ (two*i)) (pw x two))).eqTrans
    (weight.eqTrans (rem_of_eq (mul_comm (pw g (two*a)) (pw ℓ (two*i)))))
  exact left.eqSymm.eqTrans (eq.eqTrans swapped)


private theorem move_square_inputs (g ℓ i x x' y y' M : PTm n)
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y')
    (ratio : Γ ⊢[PRAAx] squareRatio g ℓ i x y M) : Γ ⊢[PRAAx] squareRatio g ℓ i x' y' M := by
  have left := rem_of_eq (M := M) (congrPw (.eqRefl g) (congrMul (.eqRefl two) hy))
  have right := rem_of_eq (M := M) (congrMul (.eqRefl (pw ℓ (two*i)))
    (congrPw (.eqRefl g) (congrMul (.eqRefl two) hx)))
  exact left.eqSymm.eqTrans (ratio.eqTrans right)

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
  have codeEq : Γ ⊢[PRAAx] embeddedCode N x H B ≐ embeddedCode N y H B :=
    congrAp2 (sumF _) (.eqRefl N) (congrPairT (.eqRefl B) (congrPairT eqs.andE₁ (.eqRefl H)))
  exact xAt.eqTrans (codeEq.eqTrans yAt.eqSymm)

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
