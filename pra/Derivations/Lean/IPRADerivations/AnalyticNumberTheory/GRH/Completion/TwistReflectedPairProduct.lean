import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistPairReciprocity
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul

/-! Multiplication of the two sign rows in the finite theta series.
This holds at every positive reflection index, including noncandidates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReflectedPairProduct

open_ipra
open TwistOddPartSquare (oddPart)
open JacobiCharacter (positive negative congr_argument denominator_product)
open JacobiImprimitiveReflection (positiveBody negativeBody)
open DyadicCharacterReflection (reflectedBody)
open TwistPairReciprocity (reflected_parts)
open TwistOddReciprocity (reflected_factor_remainder)
open Valuation (val cof_eq pw_val_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem odd_part_pos (a : PTm n) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] oddPart a ≐ succ (pred (oddPart a)) :=
  DiophantineNumberTheory.Coprime.pos_of_eq_mul ha (cof_eq (le_refl two))

/-- The computed odd part respects multiplication of positive inputs. -/
theorem odd_part_mul (a b : PTm n) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] oddPart (a*b) ≐ oddPart a*oddPart b := by
  let A := oddPart a
  let B := oddPart b
  let P := pw two (val two (a*b))
  have split : Γ ⊢[PRAAx] P ≐ pw two (val two a)*pw two (val two b) :=
    (congrAp2 powF (ValuationMul.val_mul PhiLower.prime_two ha hb) (.eqRefl two)).eqTrans
      (pw_add two (val two a) (val two b))
  have factor : Γ ⊢[PRAAx] a*b ≐ P*(A*B) := by
    refine (congrMul (cof_eq (m := a) (le_refl two)) (cof_eq (m := b) (le_refl two))).eqTrans ?_
    change Γ ⊢[PRAAx] (pw two (val two a)*A)*(pw two (val two b)*B) ≐ P*(A*B)
    ipra_rw [split]
    ipra_ring
  exact Common.mul_cancel_eq (pw_val_pos (le_refl two))
    ((cof_eq (m := a*b) (le_refl two)).eqSymm.eqTrans factor)

abbrev rowPositive (X a i : PTm n) : PTm n :=
  let m := oddPart a
  inst2 (reflectedBody positiveBody) i (pairT X (pairT m m))

abbrev rowNegative (X a i : PTm n) : PTm n :=
  let m := oddPart a
  inst2 (reflectedBody negativeBody) i (pairT X (pairT m m))

/-- Exact signed product of the two reflected columns in a theta pair. -/
theorem row_product (X i a b : PTm n) (hi : Γ ⊢[PRAAx] lt i X)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx]
      (rowPositive X (a*b) i ≐ rowPositive X a i*rowPositive X b i+rowNegative X a i*rowNegative X b i) ⋏
      (rowNegative X (a*b) i ≐ rowPositive X a i*rowNegative X b i+rowNegative X a i*rowPositive X b i) := by
  let d := oddPart a
  let e := oddPart b
  let v := succ i
  let u := pred (d*e)*v
  have hd := odd_part_pos a ha
  have he := odd_part_pos b hb
  have hde := odd_part_pos (a*b) (Common.pos_mul ha hb)
  have factor := odd_part_mul a b ha hb
  ipra_rcases (reflected_parts X d i (Common.one_le_of_pos hd) hi) as ⟨readDP, readDN⟩
  ipra_rcases (reflected_parts X e i (Common.one_le_of_pos he) hi) as ⟨readEP, readEN⟩
  ipra_rcases (reflected_parts X (oddPart (a*b)) i (Common.one_le_of_pos hde) hi) as ⟨readP, readN⟩
  have den := denominator_product d e u hd he
  have atD := congr_argument hd (reflected_factor_remainder d e v hd he)
  have atE := congr_argument he
    ((congrAp2 remF (congrMul (congrPred (mul_comm d e)) (.eqRefl v)) (.eqRefl e)).eqTrans
      (reflected_factor_remainder e d v he hd))
  dsimp only [rowPositive, rowNegative, d, e]
  ipra_split
  · ipra_rw [readP, factor, den.andE₁, atD.andE₁, atD.andE₂, atE.andE₁, atE.andE₂,
      readDP, readDN, readEP, readEN]
  · ipra_rw [readN, factor, den.andE₂, atD.andE₁, atD.andE₂, atE.andE₁, atE.andE₂,
      readDP, readDN, readEP, readEN]

#print axioms odd_part_mul
#print axioms row_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReflectedPairProduct
