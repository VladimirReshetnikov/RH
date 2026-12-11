import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CrtResidueDecode

/-!
# Reassociation of three CRT coordinates

Refining a CRT slice by a new residue class is independent of how the
three coordinates are parenthesized. This identifies the fixed original
input entries across successive prime factors in the transform energy.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CrtResidueAssociated

open_ipra
open CrtResidueDecode (decode decode_coordinates)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Combinatorics.Binomial (pos_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At a trivial second modulus the decoder returns the first coordinate. -/
theorem decode_one_right (m a b : PTm n) : Γ ⊢[PRAAx] decode m one a b ≐ a := by
  unfold decode
  exact (congrAdd (mul_eq_zero_of_left (AnalyticNumberTheory.Euler.rem_one _)) (.eqRefl a)).eqTrans
    (zero_add a)

/-- Reassociation of the literal representative under refinement of the two CRT slices. -/
theorem decode_assoc (A B C a b c : PTm n) (hA : Γ ⊢[PRAAx] A ≐ succ (pred A))
    (hB : Γ ⊢[PRAAx] le two B) (hC : Γ ⊢[PRAAx] le two C)
    (ab : Γ ⊢[PRAAx] gcd A B ≐ one) (bc : Γ ⊢[PRAAx] gcd B C ≐ one)
    (a_bc : Γ ⊢[PRAAx] gcd A (B*C) ≐ one) (ab_c : Γ ⊢[PRAAx] gcd (A*B) C ≐ one)
    (ha : Γ ⊢[PRAAx] lt a A) (hb : Γ ⊢[PRAAx] lt b B) (hc : Γ ⊢[PRAAx] lt c C) :
    Γ ⊢[PRAAx] decode A (B*C) a (decode B C b c) ≐ decode (A*B) C (decode A B a b) c := by
  let lhs := decode A (B*C) a (decode B C b c)
  let rhs := decode (A*B) C (decode A B a b) c
  have posB : Γ ⊢[PRAAx] B ≐ succ (pred B) := by ipra_pos [hB]
  have posC : Γ ⊢[PRAAx] C ≐ succ (pred C) := by ipra_pos [hC]
  have posAB := pos_mul hA posB
  have posBC := pos_mul posB posC
  have sizeBC : Γ ⊢[PRAAx] le two (B*C) := by
    have oneC := Common.one_le_of_pos posC
    have bounded := mul_le_mul_left B oneC
    ipra_le! with [hB, bounded]
  have innerLeft := decode_coordinates B C b c posB hC bc hb hc
  have innerRight := decode_coordinates A B a b hA hB ab ha hb
  have left := decode_coordinates A (B*C) a (decode B C b c) hA sizeBC a_bc ha innerLeft.andE₁
  have right := decode_coordinates (A*B) C (decode A B a b) c posAB hC ab_c innerRight.andE₁ hc
  have rangeRight : Γ ⊢[PRAAx] lt rhs (A*(B*C)) := lt_congr (.eqRefl _) (mul_assoc _ _ _) right.andE₁
  have rightA : Γ ⊢[PRAAx] rem rhs A ≐ a :=
    (Division.rem_rem_of_mul (x := rhs) hA posAB (.eqRefl (A*B))).eqSymm.eqTrans
      ((congrAp2 remF right.andE₂.andE₁ (.eqRefl A)).eqTrans innerRight.andE₂.andE₁)
  have rightB : Γ ⊢[PRAAx] rem rhs B ≐ b :=
    (Division.rem_rem_of_mul (x := rhs) posB posAB (mul_comm A B)).eqSymm.eqTrans
      ((congrAp2 remF right.andE₂.andE₁ (.eqRefl B)).eqTrans innerRight.andE₂.andE₂)
  have reduceB := (Division.rem_rem_of_mul (x := rhs) posB posBC (.eqRefl (B*C))).eqTrans rightB
  have reduceC := (Division.rem_rem_of_mul (x := rhs) posC posBC (mul_comm B C)).eqTrans right.andE₂.andE₂
  have rightBC := AnalyticNumberTheory.CrtBijection.crt_inj posB posC bc innerLeft.andE₁
    (AnalyticNumberTheory.Multiplicative.rem_lt' posBC rhs)
    (innerLeft.andE₂.andE₁.eqTrans reduceB.eqSymm) (innerLeft.andE₂.andE₂.eqTrans reduceC.eqSymm)
  exact AnalyticNumberTheory.CrtBijection.crt_inj hA posBC a_bc left.andE₁ rangeRight
    (left.andE₂.andE₁.eqTrans rightA.eqSymm) (left.andE₂.andE₂.eqTrans rightBC)

#print axioms decode_one_right
#print axioms decode_assoc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CrtResidueAssociated
