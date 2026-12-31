import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleLiftReading
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePowerAction

/-! # Multiplication of simultaneous tuple lifts on each selected row

The product acts by the canonical representative of the tuple
product. Consequently any two realizations of that product have
congruent actions on the chosen row. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (localPack localPack_mul integral_rationalLift modAt_of_localPack_eq)
open RationalMatrixAlgebra (matMul integralRect integralRect_matMul)
open RationalMatrixValuation (intertwines_mul modAt rightAt transAt symmAt)
open RationalSplitColumn (readRow readRow_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m h f t t' j L : PTm n}

theorem unit_code_product {A B : PTm n} (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] isUnit p m A) (hb : Γ ⊢[PRAAx] isUnit p m B) :
    Γ ⊢[PRAAx] code p m (mul p m A B) ≐
      PackedRectangle.mul p m m m (code p m A) (code p m B) := by
  have u := Tuple.single_valid ha
  have v := Tuple.single_valid hb
  have x := Tuple.index_lt hp u
  have y := Tuple.index_lt hp v
  have prod := tupleWord_mul_modular hp hm x y
  unfold tupleWord tupleMul at prod
  ipra_rw [Tuple.permutation_at,Tuple.code_move false hp x y] at prod using
    [subst_code,Tuple.subst_code]
  ipra_rw* [Tuple.code_index hp u,Tuple.code_index hp v,Tuple.single_translate false hp ha hb]
    at prod using [subst_code,Tuple.subst_translate,PackedRectangle.subst_mul]
  exact prod

theorem slotWord_product (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (u : Γ ⊢[PRAAx] Tuple.valid p m f t) (v : Γ ⊢[PRAAx] Tuple.valid p m f t')
    (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] slotWord p m (Tuple.translate false p m f t t') j ≐
      PackedRectangle.mul p m m m (slotWord p m t j) (slotWord p m t' j) := by
  unfold slotWord
  ipra_rw [Tuple.translate_get false m t t' (le_trans Common.one_le_two hp) hj] using [subst_code]
  exact unit_code_product hp hm (Tuple.get_unit u hj) (Tuple.get_unit v hj)

theorem slot_matrix_integral (m t j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (slotMatrix p m t j) m m :=
  integral_rationalLift p m m (slotWord p m t j) hp

theorem coded_product {B D : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (room : Γ ⊢[PRAAx] lt (two*m+one) p) (u : Γ ⊢[PRAAx] Tuple.valid p m f t)
    (v : Γ ⊢[PRAAx] Tuple.valid p m f t') (hj : Γ ⊢[PRAAx] lt j f)
    (x : Γ ⊢[PRAAx] codedAction p m h L B t j) (y : Γ ⊢[PRAAx] codedAction p m h L D t' j) :
    Γ ⊢[PRAAx] codedAction p m h L (matMul B D (m*h) (m*h) (m*h)) (Tuple.translate false p m f t t') j := by
  ipra_obtain ⟨il,ib,xb,ax⟩ := x
  ipra_obtain ⟨_,id',yd,ay⟩ := y
  have ia := slot_matrix_integral m t j hp
  have ic := slot_matrix_integral m t' j hp
  have prod := localPack_mul one hp ia ic
  ipra_rw [Common.pw_one] at prod using [PackedRectangle.subst_mul]
  have enc := ipra_chain [prod,PackedRectangle.mul_eq p m m m ax ay,
    ← slotWord_product hp.andE₁ hm u v hj]
  have valid := Tuple.translate_valid false hp.andE₁ u v
  have word := (unit_cayley hp hm room (Tuple.get_unit valid hj)).andE₁
  have same := modAt_of_localPack_eq hp (integralRect_matMul _ _ _ _ _ _ hp ia ic)
    (slot_matrix_integral m (Tuple.translate false p m f t t') j hp) (enc.eqTrans word.eqSymm)
  exact .andI il (.andI (integralRect_matMul _ _ _ _ _ _ hp ib id')
    (.andI (transAt hp (intertwines_mul hp ia id' xb yd)
      (rightAt hp same (readRow_integral m hp il))) word))

theorem same_coded_action {B D : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] codedAction p m h L B t j) (y : Γ ⊢[PRAAx] codedAction p m h L D t j) :
    let W := readRow m h L
    Γ ⊢[PRAAx] modAt p one (matMul W B m (m*h) (m*h)) (matMul W D m (m*h) (m*h)) m (m*h) :=
  transAt hp x.andE₂.andE₂.andE₁ (symmAt hp y.andE₂.andE₂.andE₁)

#print axioms unit_code_product
#print axioms slotWord_product
#print axioms slot_matrix_integral
#print axioms coded_product
#print axioms same_coded_action

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
