import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendSignedPlaceRatio

/-! The two original prime cases reduce to trivial residues of a
short power of four or of a short even power of an odd prime. -/

set_option autoImplicit false
set_option maxHeartbeats 975000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendOriginalSparsityRatios

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (pw_one_base)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.RSA (pw_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Smooth (pw_dvd_exp)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.PrimitiveScaling (gcd_congr')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both rem_pow_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_of_eq' dvd_trans' gcd_comm_one coprime_dvd_left)
open BehrendDigitShell (shellCount)
open BehrendOriginalPlaces (l0 coefficient q1 placeGenerator dyadicIndex dyadicModulus radix placeList)
open BehrendDyadicGenerator (level_power)
open BehrendSignedPlaceRatio
  (primeComplement signedRatio squared_place_ratio equal_exponents_of_signed_ratios repeated_exponent_prime_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem two_pos : Γ ⊢[PRAAx] (two : PTm n) ≐ succ (pred two) :=
  Common.succ_pos one

private theorem power_pos (e : PTm n) : Γ ⊢[PRAAx] pw two e ≐ succ (pred (pw two e)) :=
  Common.pos_of_one_le (pw_one_le Common.one_le_two e)

private theorem two_large_power (k : PTm n) : Γ ⊢[PRAAx] le one (pw two k) :=
  pw_one_le Common.one_le_two k

private theorem odd_coprime_two_power (ℓ e : PTm n) (ℓLarge : Γ ⊢[PRAAx] le two ℓ)
    (odd : Γ ⊢[PRAAx] neg (dvd two ℓ)) :
    Γ ⊢[PRAAx] gcd (pw two e) ℓ ≐ one := by
  have ℓPos := Common.pos_of_two_le ℓLarge
  have cp := gcd_comm_one ℓPos (gcd_prime prime_two odd)
  exact gcd_comm_one (power_pos e) (coprime_pow ℓPos cp e)

private theorem unit_odd_prime_lower (q0 s : PTm n) :
    Γ ⊢[PRAAx] dyadicModulus q0 s ≐
      pw two (succ (succ (dyadicIndex q0+s))) := level_power _ _

/-- The two signed ratios for an odd prime force a trivial residue
of its short even power modulo (2^{s+1}). -/
theorem odd_prime_power_one (ℓ i j N H q0 d s r t v : PTm n)
    (ℓLarge : Γ ⊢[PRAAx] le two ℓ) (odd : Γ ⊢[PRAAx] neg (dvd two ℓ))
    (qPos : Γ ⊢[PRAAx] q0 ≐ succ (pred q0)) (fourDiv : Γ ⊢[PRAAx] dvd (two*two) q0)
    (hH : Γ ⊢[PRAAx] le one H)
    (hi : Γ ⊢[PRAAx] le one i) (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (l0 d))
    (room : Γ ⊢[PRAAx] le (pw (radix H d) N) (pw two s))
    (hr : Γ ⊢[PRAAx] lt r (shellCount N H)) (ht : Γ ⊢[PRAAx] lt t (shellCount N H))
    (hv : Γ ⊢[PRAAx] lt v (shellCount N H))
    (first : Γ ⊢[PRAAx] signedRatio ℓ i
      (entry (placeList N H q0 d s) r) (entry (placeList N H q0 d s) t) (primeComplement ℓ (q1 q0 d s)))
    (second : Γ ⊢[PRAAx] signedRatio ℓ j
      (entry (placeList N H q0 d s) r) (entry (placeList N H q0 d s) v) (primeComplement ℓ (q1 q0 d s))) :
    Γ ⊢[PRAAx] rem (pw ℓ (two*i)) (pw two (succ s)) ≐ rem one (pw two (succ s)) := by
  let a := monus j i
  let B := radix H d
  let g := placeGenerator q0 d
  let Q := q1 q0 d s
  let M := dyadicModulus q0 s
  let C := pw two (succ s)
  let k := dyadicIndex q0
  let L := two*l0 d
  have Qpos : Γ ⊢[PRAAx] Q ≐ succ (pred Q) :=
    Common.pos_of_two_le (BehrendOriginalPlaces.q1_large q0 d s qPos fourDiv)
  have guard := BehrendOriginalPlaces.generator_guards q0 d s qPos fourDiv
  have Mpower : Γ ⊢[PRAAx] M ≐ pw two (succ (succ (k+s))) := unit_odd_prime_lower q0 s
  have Mpos : Γ ⊢[PRAAx] M ≐ succ (pred M) :=
    Common.pos_of_one_le (le_congr (.eqRefl _) Mpower.eqSymm (two_large_power _))
  have CopM : Γ ⊢[PRAAx] gcd M ℓ ≐ one :=
    (gcd_congr' Mpower (.eqRefl ℓ)).eqTrans (odd_coprime_two_power ℓ _ ℓLarge odd)
  have split : Γ ⊢[PRAAx] j ≐ i+a := eq_add_of_le (le_of_lt hij)
  have splitRev : Γ ⊢[PRAAx] j ≐ a+i := split.eqTrans (add_comm _ _)
  have aPos : Γ ⊢[PRAAx] le one a := by
    have b : Γ ⊢[PRAAx] le (one+i) (a+i) :=
      le_congr ((succ_eq_add_one i).eqTrans (add_comm _ _)) splitRev hij
    exact le_of_add_le_add_right b
  have weights : Γ ⊢[PRAAx] le (two*a+two*i) L :=
    le_congr ((congrMul (.eqRefl two) splitRev).eqTrans (mul_add two a i)) (.eqRefl _)
      (mul_le_mul_left two (le_of_lt hj))
  have two_a := Common.one_le_mul two a Common.one_le_two aPos
  have two_i := Common.one_le_mul two i Common.one_le_two hi
  have second' : Γ ⊢[PRAAx] signedRatio ℓ (a+i) (entry (placeList N H q0 d s) r)
      (entry (placeList N H q0 d s) v) (primeComplement ℓ Q) := by
    let D := primeComplement ℓ Q
    let x := entry (placeList N H q0 d s) r
    let y := entry (placeList N H q0 d s) v
    have changePow := congrMul (congrPw (.eqRefl ℓ) splitRev) (.eqRefl x)
    refine .orE second (.orI₁ ?_) (.orI₂ ?_)
    · exact Prf.hyp0.eqTrans (congrAp2 remF changePow (.eqRefl D)).wk
    · exact (congrAp2 remF (congrAdd (.eqRefl y) changePow) (.eqRefl D)).wk.eqSymm.eqTrans Prf.hyp0
  have exponentsEq := equal_exponents_of_signed_ratios ℓ a i N H L g Q M (pw two s) r t v
    ℓLarge Qpos Mpos guard.andE₁ CopM guard.andE₂.andE₂.andE₁ guard.andE₂.andE₁ hH
    two_a two_i weights room hr ht hv first second'
  have Cpos : Γ ⊢[PRAAx] C ≐ succ (pred C) := power_pos (succ s)
  have eLe : Γ ⊢[PRAAx] le (succ s) (succ (succ (k+s))) :=
    Order.succ_le_succ (le_trans (le_add_left s k) (le_succ_self (k+s)))
  have draws : Γ ⊢[PRAAx] dvd C M := dvd_congr Mpower.eqSymm (pw_dvd_exp two_pos eLe)
  have gPos : Γ ⊢[PRAAx] g ≐ succ (pred g) :=
    Common.pos_of_one_le (le_add_right one (coefficient d*q0))
  have gCopC : Γ ⊢[PRAAx] gcd g C ≐ one :=
    gcd_comm_one gPos (coprime_dvd_left Cpos draws (gcd_comm_one Mpos guard.andE₂.andE₂.andE₁))
  exact repeated_exponent_prime_power ℓ i N H B g Q C r t ℓLarge Qpos Cpos
    (dvd_trans' Cpos Mpos draws guard.andE₁) (odd_coprime_two_power ℓ (succ s) ℓLarge odd)
    gCopC hr ht exponentsEq first

theorem triadic_modulus_power (d : PTm n) :
    Γ ⊢[PRAAx] coefficient d ≐ pw (num 3) (succ d) :=
  (mul_comm (num 3) (l0 d)).eqTrans (pw_succ (num 3) d).eqSymm

private theorem triadic_coprime_two (d : PTm n)
    (mPos : Γ ⊢[PRAAx] coefficient d ≐ succ (pred (coefficient d))) :
    Γ ⊢[PRAAx] gcd (coefficient d) two ≐ one := by
  let three := (num 3 : PTm n)
  have threeRem : Γ ⊢[PRAAx] rem three two ≐ one := by
    have threeEq : Γ ⊢[PRAAx] three ≐ one+two*one := by
      dsimp only [three]
      ipra_ring
    exact (congrAp2 remF threeEq (.eqRefl two)).eqTrans
      ((LeanProofs.IPRA.Division.div_mod_add_mul (x := one) (k := one) two_pos).andE₂.eqTrans
        (rem_small two_pos (le_refl two)))
  have threeOdd : Γ ⊢[PRAAx] neg (dvd two three) :=
    .impI (succ_ne_zero (threeRem.wk.eqSymm.eqTrans Prf.hyp0))
  exact gcd_comm_one mPos ((gcd_congr' (.eqRefl two) (triadic_modulus_power d)).eqTrans
    (coprime_pow two_pos (gcd_prime prime_two threeOdd) (succ d)))

/-- For the prime two the first signed ratio gives a trivial power
of four modulo the original (3ell_0). -/
theorem prime_two_power_one (i N H q0 d s r t : PTm n)
    (qPos : Γ ⊢[PRAAx] q0 ≐ succ (pred q0)) (fourDiv : Γ ⊢[PRAAx] dvd (two*two) q0)
    (hr : Γ ⊢[PRAAx] lt r (shellCount N H)) (ht : Γ ⊢[PRAAx] lt t (shellCount N H))
    (ratio : Γ ⊢[PRAAx] signedRatio two i
      (entry (placeList N H q0 d s) r) (entry (placeList N H q0 d s) t) (primeComplement two (q1 q0 d s))) :
    Γ ⊢[PRAAx] rem (pw (two*two) i) (coefficient d) ≐ rem one (coefficient d) := by
  let M := coefficient d
  let Q := q1 q0 d s
  let g := placeGenerator q0 d
  let B := radix H d
  let E := BehrendShellExponents.exponents N H B
  let P := pw two (two*i)
  have Qpos : Γ ⊢[PRAAx] Q ≐ succ (pred Q) :=
    Common.pos_of_two_le (BehrendOriginalPlaces.q1_large q0 d s qPos fourDiv)
  have Mpos : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le
    (Common.one_le_mul _ _ (Common.one_le_succ two) (pw_one_le (Common.one_le_succ two) d))
  have fact : Γ ⊢[PRAAx] Q ≐ M*(q0*pw two s) := by
    dsimp only [Q,q1,M]
    ipra_ring
  have dM := dvd_of_eq' Mpos fact
  have h := squared_place_ratio two i N H B g Q M r t (le_refl two) Qpos Mpos dM
    (triadic_coprime_two d Mpos) hr ht ratio
  have gen : Γ ⊢[PRAAx] rem g M ≐ rem one M :=
    (LeanProofs.IPRA.Division.div_mod_add_mul (x := one) (k := q0) Mpos).andE₂
  have trivial (e : PTm n) : Γ ⊢[PRAAx] rem (pw g (two*e)) M ≐ rem one M :=
    (rem_pow_congr Mpos gen (two*e)).eqTrans (congrAp2 remF (pw_one_base _) (.eqRefl M))
  have cancel := (rem_mul_congr_both Mpos (.eqRefl (rem P M)) (trivial (entry E r))).eqTrans
    (congrAp2 remF (Common.mul_one_right P) (.eqRefl M))
  have squareTwo := (pw_succ (Γ := Γ) two one).eqTrans (congrMul (Common.pw_one two) (.eqRefl two))
  have read : Γ ⊢[PRAAx] pw (two*two) i ≐ P :=
    (congrPw squareTwo.eqSymm (.eqRefl i)).eqTrans (pw_mul two two i)
  exact (congrAp2 remF read (.eqRefl M)).eqTrans
    (cancel.eqSymm.eqTrans (h.eqSymm.eqTrans (trivial (entry E t))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendOriginalSparsityRatios
