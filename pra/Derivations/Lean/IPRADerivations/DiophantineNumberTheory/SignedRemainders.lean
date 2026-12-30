import IPRADerivations.DiophantineNumberTheory.SignedEuclidean

/-! # Congruence and exact division for signed integers

Compute a residue after an exact signed division by first reducing
the numerator modulo the scaled modulus. This works for negative
numerators and gives a natural digit without sign branching. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A signed quotient and an in-range natural digit identify the remainder. -/
theorem remainder_of_divmod (P r : PTm n) (a q : ZT n) (hP : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat P*q+ZT.ofNat r)) (hr : Γ ⊢[PRAAx] lt r P) :
    Γ ⊢[PRAAx] remainder a P ≐ r := by
  let k := q - quotient a P
  have ha := euclidean a P hP
  have common : Γ ⊢[PRAAx] P*k.neg+remainder a P ≐ P*k.pos+r := by
    have ek := ZT.toZ_sub (Γ := Γ) q (quotient a P)
    change Groth.ι (Q.mk Γ k.pos) - Groth.ι (Q.mk Γ k.neg) = _ at ek
    ipra_lc ZT.toZ_eq h - ZT.toZ_eq ha.andE₁ - 𝔞 P * ek
  exact (euclid_unique common ha.andE₂ hr).andE₂

/-- Signed multiples of the modulus give equal computed residues. -/
theorem same_residue (P : PTm n) (a b k : ZT n) (hP : Γ ⊢[PRAAx] le one P)
    (e : Γ ⊢[PRAAx] ZT.eq (a-b) (ZT.ofNat P*k)) :
    Γ ⊢[PRAAx] remainder a P ≐ remainder b P := by
  have d := euclidean b P hP
  refine remainder_of_divmod P _ a (k+quotient b P) hP ?_ d.andE₂
  ipra_lc ZT.toZ_eq e + ZT.toZ_eq d.andE₁

/-- Natural numbers have their original native remainder. -/
theorem remainder_nat (P g : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] remainder (ZT.ofNat g) P ≐ rem g P := by
  have read := natural_divmod g P hP
  refine remainder_of_divmod P _ _ (ZT.ofNat (quo g P)) hP ?_ read.andE₂
  ipra_lc natEq read.andE₁

theorem reduced_natural (P r : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hr : Γ ⊢[PRAAx] lt r P) :
    Γ ⊢[PRAAx] remainder (ZT.ofNat r) P ≐ r := by
  exact (remainder_nat P r hP).eqTrans
    (div_mod_unique_at (Common.pos_of_one_le' P hP)
      (show Γ ⊢[PRAAx] r ≐ P*zero+r by ipra_ring) hr).andE₂

/-- Negative integers use the reduced complementary digit, including
the zero remainder case. -/
theorem remainder_neg_nat (P g : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] remainder (-ZT.ofNat g) P ≐ rem (monus P (rem g P)) P := by
  let r := rem g P
  let w := monus P r
  have gDiv := natural_divmod g P hP
  have cut := eq_add_of_le (le_of_lt gDiv.andE₂)
  have e : Γ ⊢[PRAAx] ZT.eq (-ZT.ofNat g-ZT.ofNat w)
      (ZT.ofNat P*(-ZT.ofNat (quo g P)-ZT.ofNat one)) := by
    ipra_lc -natEq gDiv.andE₁+natEq cut
  exact (same_residue P _ _ _ hP e).eqTrans (remainder_nat P w hP)

/-- Reducing two signed integers separately, adding, and reducing once
more gives the same literal digit as adding them first. -/
theorem remainder_add (P : PTm n) (a b : ZT n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] remainder (a+b) P ≐ rem (remainder a P+remainder b P) P := by
  have e : Γ ⊢[PRAAx] ZT.eq ((a+b)-ZT.ofNat (remainder a P+remainder b P))
      (ZT.ofNat P*(quotient a P+quotient b P)) := by
    ipra_lc ZT.toZ_eq (euclidean a P hP).andE₁ + ZT.toZ_eq (euclidean b P hP).andE₁
  exact (same_residue P _ _ _ hP e).eqTrans (remainder_nat P _ hP)

/-- A multiple of D reduces to a multiple of D, with an exact digit. -/
theorem scaled_remainder (D m : PTm n) (a q : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat D*q)) :
    Γ ⊢[PRAAx] remainder a (D*m) ≐ D*remainder q m := by
  have d := euclidean q m hm
  refine remainder_of_divmod _ _ a (quotient q m) (Common.one_le_mul D m hd hm) ?_
    (Order.mul_lt_mul_left hd d.andE₂)
  ipra_lc ZT.toZ_eq h + 𝔞 D * ZT.toZ_eq d.andE₁

theorem exact_digit (D m : PTm n) (a q : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat D*q)) :
    Γ ⊢[PRAAx] quo (remainder a (D*m)) D ≐ remainder q m := by
  have e := (scaled_remainder D m a q hd hm h).eqTrans (add_zero _).eqSymm
  exact (div_mod_unique_at (Common.pos_of_one_le' D hd) e hd).andE₁

#print axioms same_residue
#print axioms remainder_of_divmod
#print axioms reduced_natural
#print axioms remainder_nat
#print axioms remainder_neg_nat
#print axioms remainder_add
#print axioms scaled_remainder
#print axioms exact_digit

end LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
