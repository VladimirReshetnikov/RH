import IPRADerivations.Core.Parity
import IPRADerivations.DiophantineNumberTheory.SignedMultiples

/-! # The binary phase of a signed multiple

If D divides −a, the signed integers a and −a have the same residue
modulo 2D. Dividing that residue by D recovers a single bit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem binary_phase (D b : PTm n) (a : ZT n)
    (hd : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] remainder (-a) D ≐ zero)
    (hb : Γ ⊢[PRAAx] quo (remainder (-a) (D*two)) D ≐ b) :
    Γ ⊢[PRAAx] lt b two ⋏ remainder (-a) (D*two) ≐ D*b ⋏ remainder a (D*two) ≐ D*b := by
  have d := multiple_of_zero hd ha
  have bit := (exact_digit D two _ _ hd Common.one_le_two d).eqSymm.eqTrans hb
  have r := (scaled_remainder D two _ _ hd Common.one_le_two d).eqTrans
    (congrMul (.eqRefl D) bit)
  have same := same_residue (D*two) (-a) a (quotient (-a) D)
    (Common.one_le_mul D two hd Common.one_le_two) (by ipra_zlc [two] 2 * d)
  exact .andI (lt_congr bit (.eqRefl _) (remainder_range _ _ Common.one_le_two))
    (.andI r (same.eqSymm.eqTrans r))

theorem binary_phase_exact (D b : PTm n) (a : ZT n)
    (hd : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] remainder (-a) D ≐ zero)
    (hb : Γ ⊢[PRAAx] quo (remainder (-a) (D*two)) D ≐ b) :
    Γ ⊢[PRAAx] ZT.eq (-a) (ZT.ofNat (D*two) * quotient (-a) (D*two) + ZT.ofNat (D*b)) ⋏
      ZT.eq a (ZT.ofNat (D*two) * quotient a (D*two) + ZT.ofNat (D*b)) := by
  have d (t : ZT n) (h : Γ ⊢[PRAAx] remainder t (D*two) ≐ D*b) :
      Γ ⊢[PRAAx] ZT.eq t (ZT.ofNat (D*two) * quotient t (D*two) + ZT.ofNat (D*b)) := by
    ipra_lc ZT.toZ_eq (euclidean t _ (Common.one_le_mul D two hd Common.one_le_two)).andE₁ + natEq h
  have r := (binary_phase D b a hd ha hb).andE₂
  exact .andI (d _ r.andE₁) (d _ r.andE₂)

#print axioms binary_phase
#print axioms binary_phase_exact

end LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
