import IPRADerivations.Algebra.PolynomialWords.RootlessNonresidue
import IPRADerivations.DiophantineNumberTheory.ResidueCharacter

/-! # The sign of `−q` modulo `p`, and a root of `X² + q` at the split primes

For a prime `q ≡ 3 (mod 4)` and an odd prime `p ≠ q`, both given by terms,

  `signBit p ((p − 1) q) = signBit q p`       (`neg_sign_reciprocal`),

the classical `(−q/p) = (p/q)`. It follows from the first supplementary law,
the reciprocity law in its two residue-class forms, and multiplicativity of the
sign bit on units (`sign_mul_zz`, `sign_mul_zo`, `sign_mul_oz`, `sign_mul_oo`,
which restate `ResidueCharacter.rb_mul` for the sign bit).

`RootlessNonresidue.noRoot_of_nonresidue` is the half "nonsquare ⇒ no root".
Here is the other half: if `p` is a square modulo `q`, then some `x < p` has
`p ∣ x² + q` (`root_of_residue`), and consequently a rootless `X² + q` forces
`p` to be a nonsquare modulo `q` (`nonresidue_of_noRoot`). -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrEqb')
open LeanProofs.IPRA.DiophantineNumberTheory
open QuadraticReciprocityGoal (signBit assumptions)
open QuadraticReciprocity (sign_eq)
open ReciprocityClasses (sign_cases qr_opposite qr_equal_left)
open QuadraticSupplements (root_of_sign rb_of_sign_zero rb_of_sign_one minus_one_law)
open ResidueCharacter (rb_mul eqb_one_zero eqb_zero_one)
open UnitInvolution (unit_of_lt)
open WilsonProduct (pred_pos)
open ModularCertificate (rem_add_congr)
open Coprime (dvd_mul' dvd_self' gcd_comm_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

section SignProduct

variable {p a b : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
  (ha1 : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb1 : Γ ⊢[PRAAx] b ≐ succ (pred b))
  (hca : Γ ⊢[PRAAx] gcd p a ≐ one) (hcb : Γ ⊢[PRAAx] gcd p b ≐ one)
include hp hodd ha1 hb1 hca hcb

/-- The product of two squares is a square. -/
theorem sign_mul_zz (hA : Γ ⊢[PRAAx] signBit p a ≐ zero) (hB : Γ ⊢[PRAAx] signBit p b ≐ zero) :
    Γ ⊢[PRAAx] signBit p (a * b) ≐ zero :=
  (sign_eq p (a * b)).eqTrans ((congrMonus (.eqRefl one)
    ((rb_mul hp hodd ha1 hb1 hca hcb).eqTrans
      ((congrEqb' (rb_of_sign_zero hA) (rb_of_sign_zero hB)).eqTrans (eqb_of_eq (.eqRefl one))))).eqTrans
    (monus_self one))

/-- The product of a square and a nonsquare is a nonsquare. -/
theorem sign_mul_zo (hA : Γ ⊢[PRAAx] signBit p a ≐ zero) (hB : Γ ⊢[PRAAx] signBit p b ≐ one) :
    Γ ⊢[PRAAx] signBit p (a * b) ≐ one :=
  (sign_eq p (a * b)).eqTrans ((congrMonus (.eqRefl one)
    ((rb_mul hp hodd ha1 hb1 hca hcb).eqTrans
      ((congrEqb' (rb_of_sign_zero hA) (rb_of_sign_one hB)).eqTrans eqb_one_zero))).eqTrans
    (monus_zero one))

/-- The product of a nonsquare and a square is a nonsquare. -/
theorem sign_mul_oz (hA : Γ ⊢[PRAAx] signBit p a ≐ one) (hB : Γ ⊢[PRAAx] signBit p b ≐ zero) :
    Γ ⊢[PRAAx] signBit p (a * b) ≐ one :=
  (sign_eq p (a * b)).eqTrans ((congrMonus (.eqRefl one)
    ((rb_mul hp hodd ha1 hb1 hca hcb).eqTrans
      ((congrEqb' (rb_of_sign_one hA) (rb_of_sign_zero hB)).eqTrans eqb_zero_one))).eqTrans
    (monus_zero one))

/-- The product of two nonsquares is a square. -/
theorem sign_mul_oo (hA : Γ ⊢[PRAAx] signBit p a ≐ one) (hB : Γ ⊢[PRAAx] signBit p b ≐ one) :
    Γ ⊢[PRAAx] signBit p (a * b) ≐ zero :=
  (sign_eq p (a * b)).eqTrans ((congrMonus (.eqRefl one)
    ((rb_mul hp hodd ha1 hb1 hca hcb).eqTrans
      ((congrEqb' (rb_of_sign_one hA) (rb_of_sign_one hB)).eqTrans (eqb_of_eq (.eqRefl zero))))).eqTrans
    (monus_self one))

end SignProduct

private theorem bit_of_sum_zero {s t : PTm n} (opp : Γ ⊢[PRAAx] s + t ≐ one) (ht : Γ ⊢[PRAAx] t ≐ zero) :
    Γ ⊢[PRAAx] s ≐ one := by
  ipra_lc natEq opp - natEq ht

private theorem bit_of_sum_one {s t : PTm n} (opp : Γ ⊢[PRAAx] s + t ≐ one) (ht : Γ ⊢[PRAAx] t ≐ one) :
    Γ ⊢[PRAAx] s ≐ zero := by
  ipra_lc natEq opp - natEq ht

/-- `(−q/p) = (p/q)` for a prime `q ≡ 3 (mod 4)` and an odd prime `p ≠ q`. -/
theorem neg_sign_reciprocal {p q : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (op : Γ ⊢[PRAAx] par p ≐ one)
    (oq : Γ ⊢[PRAAx] par q ≐ one) (h3q : Γ ⊢[PRAAx] par (half q) ≐ one)
    (ne : Γ ⊢[PRAAx] neg (p ≐ q)) :
    Γ ⊢[PRAAx] signBit p (pred p * q) ≐ signBit q p := by
  have pos := prime_eq_succ_pred hp
  have posq := prime_eq_succ_pred hq
  have m1 := pred_pos hp.andE₁
  have gm : Γ ⊢[PRAAx] gcd p (pred p) ≐ one :=
    gcd_comm_one pos (unit_of_lt hp m1 (Common.pred_lt pos))
  have unit : Γ ⊢[PRAAx] neg (dvd p q) :=
    .impI (ne.wk.impE (prime_dvd_prime_eq hp.wk hq.wk Prf.hyp0))
  have gq : Γ ⊢[PRAAx] gcd p q ≐ one := gcd_prime hp unit
  have A : Γ ⊢[PRAAx] assumptions p q := .andI hp (.andI hq (.andI op (.andI oq ne)))
  have first := minus_one_law hp op
  ipra_cases (par_cases (half p)) as [hz,h1] with [hp,op,m1,posq,gm,gq,A,first,h3q]
  · have s1 := first.eqTrans hz
    have same := qr_equal_left A hz
    ipra_cases (sign_cases q p) as [t0,t1] with [hp,op,m1,posq,gm,gq,s1,same]
    · exact (sign_mul_zz hp op m1 posq gm gq s1 (same.eqTrans t0)).eqTrans t0.eqSymm
    · exact (sign_mul_zo hp op m1 posq gm gq s1 (same.eqTrans t1)).eqTrans t1.eqSymm
  · have s1 := first.eqTrans h1
    have opp := qr_opposite A h1 h3q
    ipra_cases (sign_cases q p) as [t0,t1] with [hp,op,m1,posq,gm,gq,s1,opp]
    · exact (sign_mul_oo hp op m1 posq gm gq s1 (bit_of_sum_zero opp t0)).eqTrans t0.eqSymm
    · exact (sign_mul_oz hp op m1 posq gm gq s1 (bit_of_sum_one opp t1)).eqTrans t1.eqSymm

/-- A prime `q ≡ 3 (mod 4)` and an odd prime `p ≠ q` that is a square modulo `q`: some `x < p`
has `p ∣ x² + q`. -/
theorem root_of_residue {p q : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (op : Γ ⊢[PRAAx] par p ≐ one)
    (oq : Γ ⊢[PRAAx] par q ≐ one) (h3q : Γ ⊢[PRAAx] par (half q) ≐ one)
    (ne : Γ ⊢[PRAAx] neg (p ≐ q)) (hq' : Γ ⊢[PRAAx] signBit q p ≐ zero) :
    ∃ x : PTm n, Γ ⊢[PRAAx] lt x p ⋏ (rem (x * x + q) p ≐ zero) := by
  have pos := prime_eq_succ_pred hp
  have root := root_of_sign ((neg_sign_reciprocal hp hq op oq h3q ne).eqTrans hq')
  have top : Γ ⊢[PRAAx] pred p * q + q ≐ p * q :=
    (by ipra_ring : Γ ⊢[PRAAx] pred p * q + q ≐ succ (pred p) * q).eqTrans
      (congrMul pos.eqSymm (.eqRefl _))
  exact ⟨_, .andI root.andE₁ ((rem_add_congr pos root.andE₂ (.eqRefl (rem q p))).eqTrans
    ((congrAp2 remF top (.eqRefl p)).eqTrans (dvd_mul' pos q (dvd_self' pos))))⟩

/-- If `X² + q` has no root modulo an odd prime `p ≠ q`, with `q ≡ 3 (mod 4)` prime, then `p` is a
nonsquare modulo `q`. -/
theorem nonresidue_of_noRoot {p q : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (op : Γ ⊢[PRAAx] par p ≐ one)
    (oq : Γ ⊢[PRAAx] par q ≐ one) (h3q : Γ ⊢[PRAAx] par (half q) ≐ one)
    (ne : Γ ⊢[PRAAx] neg (p ≐ q)) (miss : Γ ⊢[PRAAx] noRoot p q) :
    Γ ⊢[PRAAx] signBit q p ≐ one := by
  ipra_cases (sign_cases q p) as [t0,t1] with [hp,hq,op,oq,h3q,ne,miss]
  · obtain ⟨x, hx⟩ := root_of_residue hp hq op oq h3q ne t0
    have hlt := hx.andE₁
    have nr := miss
    unfold noRoot at nr
    ipra_specialize nr at x as nz with [hlt] using [neg,rem,pw]
    exact .botE _ (nz.impE ((congrAp2 remF (congrAdd (Common.pw_two x) (.eqRefl _)) (.eqRefl _)).eqTrans
      hx.andE₂))
  · exact t1

#print axioms sign_mul_zz
#print axioms sign_mul_zo
#print axioms sign_mul_oz
#print axioms sign_mul_oo
#print axioms neg_sign_reciprocal
#print axioms root_of_residue
#print axioms nonresidue_of_noRoot

end LeanProofs.IPRA.Algebra.PolynomialWords
