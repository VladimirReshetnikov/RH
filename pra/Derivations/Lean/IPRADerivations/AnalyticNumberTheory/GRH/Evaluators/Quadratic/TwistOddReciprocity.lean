import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.TwistPrimeReciprocity
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.Smooth
import IPRADerivations.Foundations.StrongInduction

/-! # Signed twist reciprocity at every odd denominator -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddReciprocity

open_ipra
open JacobiCharacter (positive negative subst_positive subst_negative congr_argument denominator_product)
open JacobiNumeratorProduct (law_at_prime)
open TwistPrimeReciprocity (reciprocityParts reflected_at_prime)
open Primes (lpf)
open Valuation (isP isP_01 isP_of_prime prime_of_isP)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A positive factor of a positive denominator reads the same reflected numerator
using the modulus of the factor. -/
theorem reflected_factor_remainder (d e q : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) : Γ ⊢[PRAAx] rem (pred (d*e)*q) d ≐ rem (pred d*q) d := by
  have product : Γ ⊢[PRAAx] pred (d*e)*q ≐ d*(pred e*q)+pred d*q := by
    ipra_lc - 𝔞 q * natEq (Common.pos_mul hd he) + 𝔞 (d*q) * natEq he + 𝔞 q * natEq hd
  exact (congrAp2 remF product (.eqRefl d)).eqTrans (rem_add_mul hd (pred e*q) (pred d*q))

private theorem at_product (d e q : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (hq : Γ ⊢[PRAAx] Primes.prime q)
    (oq : Γ ⊢[PRAAx] par q ≐ one) (left : Γ ⊢[PRAAx] reciprocityParts d q)
    (right : Γ ⊢[PRAAx] reciprocityParts e q) : Γ ⊢[PRAAx] reciprocityParts (d*e) q := by
  let x := pred (d*e)*q
  have readD := congr_argument hd (reflected_factor_remainder d e q hd he)
  have readE := congr_argument he
    ((congrAp2 remF (congrMul (congrPred (mul_comm d e)) (.eqRefl q)) (.eqRefl e)).eqTrans
      (reflected_factor_remainder e d q he hd))
  have den := denominator_product d e x hd he
  have num : Γ ⊢[PRAAx]
      (positive q (d*e) ≐ positive q d*positive q e+negative q d*negative q e) ⋏
      (negative q (d*e) ≐ positive q d*negative q e+negative q d*positive q e) :=
    law_at_prime q d e hq oq
  ipra_split
  · ipra_rw [num.andE₁, den.andE₁, left.andE₁, left.andE₂, right.andE₁, right.andE₂,
      readD.andE₁, readD.andE₂, readE.andE₁, readE.andE₂]
  · ipra_rw [num.andE₂, den.andE₂, left.andE₁, left.andE₂, right.andE₁, right.andE₂,
      readD.andE₁, readD.andE₂, readE.andE₁, readE.andE₂]

private theorem at_one (q : PTm n) (hq : Γ ⊢[PRAAx] Primes.prime q) :
    Γ ⊢[PRAAx] reciprocityParts one q := by
  have a := JacobiCharacter.remainder_parts q one (Common.pos_of_two_le hq.andE₁)
  have b := JacobiCharacter.prime_parts q (rem one q) hq
  have c := JacobiCharacter.one_parts (Γ := Γ) (pred one*q)
  exact .andI (a.andE₁.eqSymm.eqTrans (b.andE₁.eqTrans ((quad_oneP hq).eqTrans c.andE₁.eqSymm)))
    (a.andE₂.eqSymm.eqTrans (b.andE₂.eqTrans ((quad_oneM hq).eqTrans c.andE₂.eqSymm)))

private abbrev gap (m q : PTm n) : PTm n :=
  monus one (eqb (positive q m) (positive m (pred m*q))) +
  monus one (eqb (negative q m) (negative m (pred m*q)))

private abbrev violation (m q : PTm n) : PTm n :=
  isP q * (eqb (rem q (num 8)) (num 7) * (eqb (par m) one * gap m q))

private abbrev body : PTm 2 := violation (var 0) (var 1)

private theorem body_at (m q : PTm n) : inst2 body m q = violation m q := by
  simp only [body, violation, gap, inst2, subst_eqb, subst_ap2, subst_ap1,
    PTm.subst_monus, PTm.subst_add, PTm.subst_mul, subst_positive, subst_negative, PTm.subst_pred,
    PTm.subst_num, PTm.subst_succ, PTm.subst_zero, one, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem zero_of_read (m q : PTm n) (read : Γ ⊢[PRAAx] reciprocityParts m q) :
    Γ ⊢[PRAAx] violation m q ≐ zero := by
  have p := (congrMonus (.eqRefl one) (eqb_of_eq read.andE₁)).eqTrans (monus_self one)
  have m := (congrMonus (.eqRefl one) (eqb_of_eq read.andE₂)).eqTrans (monus_self one)
  exact mul_eq_zero_of_right (mul_eq_zero_of_right (mul_eq_zero_of_right
    ((congrAdd p m).eqTrans (add_zero zero))))

private theorem read_of_zero (m q : PTm n) (hp : Γ ⊢[PRAAx] isP q ≐ one)
    (res : Γ ⊢[PRAAx] rem q (num 8) ≐ num 7) (odd : Γ ⊢[PRAAx] par m ≐ one)
    (h : Γ ⊢[PRAAx] violation m q ≐ zero) : Γ ⊢[PRAAx] reciprocityParts m q := by
  change Γ ⊢[PRAAx] isP q * (eqb (rem q (num 8)) (num 7) * (eqb (par m) one * gap m q)) ≐ zero at h
  ipra_rw [hp, eqb_of_eq res, eqb_of_eq odd] at h
  have read : Γ ⊢[PRAAx] gap m q ≐ zero :=
    (by ipra_ring : Γ ⊢[PRAAx] gap m q ≐ one*(one*(one*gap m q))).eqTrans h
  exact .andI (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_left read))
    (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_right read))

private theorem positive_of_odd (m : PTm n) (odd : Γ ⊢[PRAAx] par m ≐ one) :
    Γ ⊢[PRAAx] le one m := by
  ipra_rcases zero_or_succ m as h | h with [odd]
  · exact .botE _ (Mobius.one_ne_zero'.impE
      (odd.eqSymm.eqTrans ((congrAp1 parF h).eqTrans par_zero)))
  · exact Common.one_le_of_pos h

private theorem induction_step (m q : PTm n) (prior : Γ ⊢[PRAAx] ap2 (sumF body) m q ≐ zero) :
    Γ ⊢[PRAAx] inst2 body m q ≐ zero := by
  rw [body_at]
  ipra_rcases isP_01 q as notPrime | prime with [prior]
  · exact mul_eq_zero_of_left notPrime
  · ipra_rcases eq_or_ne (rem q (num 8)) (num 7) as residue | other with [prior, prime]
    · ipra_rcases eq_or_ne (par m) one as odd | even with [prior, prime, residue]
      · have hq := prime_of_isP prime
        ipra_rcases lt_or_eq_of_le (positive_of_odd m odd) as large | single with
          [prior, prime, residue, odd, hq]
        · let d := lpf m
          let e := quo m d
          have factor : _ ⊢[PRAAx] m ≐ d*e := Smooth.K_split large
          have hd := (Smooth.lpf_two large).andE₁
          have he := Smooth.cof_pos large
          have lower := Smooth.cof_lt large
          have oddM := (Mobius.rem_par m).eqTrans odd
          have oddD := (Mobius.rem_par d).eqSymm.eqTrans
            (PhiLower.odd_right_factor (factor.eqTrans (mul_comm d e)) oddM)
          have oddE := (Mobius.rem_par e).eqSymm.eqTrans (PhiLower.odd_right_factor factor oddM)
          have prev := sum_zero_elim body prior lower
          rw [body_at] at prev
          have fromD := reflected_at_prime d q hd hq oddD residue
          have fromE := read_of_zero e q prime residue oddE prev
          have combined := at_product d e q (Common.pos_of_two_le hd.andE₁) he hq
            (TwistPrimeResidues.half_at_class q residue).andE₂ fromD fromE
          apply zero_of_read
          ipra_eqSubst (reciprocityParts (var 0) (Syn.shift q)) using factor.eqSymm, combined
            [reciprocityParts, subst_positive, subst_negative, Syn.subst_inst_shift, PTm.subst_pred]
        · have singleRead := at_one q hq
          apply zero_of_read
          ipra_eqSubst (reciprocityParts (var 0) (Syn.shift q)) using single, singleRead
            [reciprocityParts, subst_positive, subst_negative, Syn.subst_inst_shift, PTm.subst_pred]
      · exact mul_eq_zero_of_right (mul_eq_zero_of_right (mul_eq_zero_of_left (eqb_of_ne even)))
    · exact mul_eq_zero_of_right (mul_eq_zero_of_left (eqb_of_ne other))

/-- The signed reciprocity comparison holds for every odd denominator,
including one, prime powers, and numbers sharing a factor with the twist prime. -/
theorem reflected_at_odd (m q : PTm n) (hq : Γ ⊢[PRAAx] Primes.prime q)
    (odd : Γ ⊢[PRAAx] par m ≐ one) (residue : Γ ⊢[PRAAx] rem q (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] reciprocityParts m q := by
  have h := strong_ind (Γ := Γ) body induction_step m q
  rw [body_at] at h
  exact read_of_zero m q (isP_of_prime hq) residue odd h

#print axioms reflected_factor_remainder
#print axioms reflected_at_odd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddReciprocity
