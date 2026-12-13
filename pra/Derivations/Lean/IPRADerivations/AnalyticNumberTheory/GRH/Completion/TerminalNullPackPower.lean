import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackDecode

/-! The same residue prime reads every positive precision of the
prescribed monic packet. This keeps the two input vectors unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector
  pack_residue_vector_at pack_residue_vector_lt decoded_pack_equal_residues product_vector_congr_residues)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPrimeInverse (primeWordAction)
open HeckeColengthPrimePrecision (product_vector_prime_precision_at)
open HeckeColengthPrimeWordProduct (prime_word_action_polynomial_product)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftTensor (p D H : PTm n) :=
  monicProductWord (pw p (succ H)) D (prescribedMonicWord p (succ H) D)

def liftPacket (p D S H : PTm n) := rawPacketFromTensor (pw p (succ H)) D (liftTensor p D H) S

ipra_subst liftTensor
ipra_subst liftPacket

theorem lift_fields (p D S H : PTm n) :
    let P := liftPacket p D S H
    Γ ⊢[PRAAx] modulus P ≐ pw p (succ H) ⋏ width P ≐ D := by
  have f := raw_packet_tensor_unit_fields (Γ := Γ) (pw p (succ H)) D (liftTensor p D H) S
  exact .andI f.andE₁ f.andE₂.andE₁

theorem lift_multiple (p D S H : PTm n) :
    Γ ⊢[PRAAx] modulus (liftPacket p D S H) ≐ p * pw p H :=
  (lift_fields p D S H).andE₁.eqTrans ((pw_succ p H).eqTrans (mul_comm _ _))

theorem lift_positive (p D S H : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (modulus (liftPacket p D S H)) :=
  le_congr (.eqRefl _) (lift_fields p D S H).andE₁.eqSymm
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)

private theorem repack_digit (q p m T D X Y j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (mul : Γ ⊢[PRAAx] q ≐ p*m) (hj : Γ ⊢[PRAAx] lt j D) :
    let Y' := residueWordVector p D (packResidueVector p D Y)
    Γ ⊢[PRAAx] coef p (packResidueVector p D (productVector q T D X Y)) j ≐
      coef p (packResidueVector p D (productVector q T D X Y')) j := by
  intro Y'
  have step (Z : PTm n) := (pack_residue_vector_at p D (productVector q T D X Z) j hp hj).eqTrans
    (product_vector_prime_precision_at q p m T D X Z j hq hp mul hj)
  have same := product_vector_congr_residues p T D X Y X Y' hp
    (.allI (.impI (.eqRefl _))) (decoded_pack_equal_residues p D Y hp)
  exact (step Y).eqTrans ((entry_congr same (.eqRefl _)).eqTrans (step Y').eqSymm)

private theorem repack_product (q p m T D X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (mul : Γ ⊢[PRAAx] q ≐ p*m) :
    let Y' := residueWordVector p D (packResidueVector p D Y)
    Γ ⊢[PRAAx] packResidueVector p D (productVector q T D X Y) ≐
      packResidueVector p D (productVector q T D X Y') := by
  dsimp only
  refine word_ext hp (pack_residue_vector_lt p D _ hp) (pack_residue_vector_lt p D _ hp) ?_
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have mul' : Δ ⊢[PRAAx] Syn.shift q ≐ Syn.shift p * Syn.shift m := by
    simpa only [Δ,Syn.shift,Fm.shift,Fm.subst_eq,PTm.subst_mul] using (mul.shift.wk :
      Δ ⊢[PRAAx] (q ≐ p*m).shift)
  simpa only [Syn.shift,subst_packResidueVector,subst_productVector,residueWordVector,subst_digitRows] using
    repack_digit (Syn.shift q) (Syn.shift p) (Syn.shift m) (Syn.shift T) (Syn.shift D)
      (Syn.shift X) (Syn.shift Y) (var 0) (Order.shift_one_le hq).wk (Order.shift_one_le hp).wk
      mul' Prf.hyp0

theorem pack_product_lift (p D S H X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    let P := liftPacket p D S H
    let C := liftTensor p D H
    Γ ⊢[PRAAx] packResidueVector p D
      (productVector (modulus P) (productTable P C) (width P) X Y) ≐
      WordField.mul p D (firstMonicIrreducibleWord p D)
        (packResidueVector p D X) (packResidueVector p D Y) := by
  intro P C
  let q := pw p (succ H)
  let W := packResidueVector p D Y
  let T := productTable P C
  let d := width P
  have pos := le_trans Common.one_le_two hp.andE₁
  have qge : Γ ⊢[PRAAx] le p q := le_base_pw (Common.one_le_succ H)
  have multiple : Γ ⊢[PRAAx] q ≐ p * pw p H := (pw_succ p H).eqTrans (mul_comm _ _)
  have room := le_trans (le_add_right (D+D) D) (WordField.wide (Γ := Γ) D)
  have read := prime_word_action_polynomial_product q p (pw p H) (WordField.width D) D
    (firstMonicIrreducibleWord p D) S zero X W (le_trans hp.andE₁ qge) hp.andE₁ qge multiple
    hD (WordField.search_succeeds hp hD) room (pack_residue_vector_lt p D Y pos)
  have dEq : Γ ⊢[PRAAx] d ≐ D := (lift_fields p D S H).andE₂
  have a := repack_product (modulus P) p (pw p H) T d X Y (lift_positive p D S H hp)
    pos (lift_multiple p D S H)
  refine .eqTrans ?_ read
  have input : Γ ⊢[PRAAx] packResidueVector p d Y ≐ W := by
    ipra_congr (packResidueVector (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,dEq,.eqRefl Y]
  refine .eqTrans ?_ (a.eqTrans ?_)
  · ipra_congr (packResidueVector (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,dEq.eqSymm,.eqRefl (productVector (modulus P) T d X Y)]
  · change Γ ⊢[PRAAx] _ ≐ primeWordAction P C p X W
    unfold primeWordAction
    ipra_congr (packResidueVector (var 0) (var 1) (productVector (var 2) (var 3) (var 1)
      (var 4) (residueWordVector (var 0) (var 1) (var 5))) : PTm 6)
      with [.eqRefl p,.eqRefl d,.eqRefl (modulus P),.eqRefl T,.eqRefl X,input]

#print axioms lift_fields
#print axioms lift_multiple
#print axioms lift_positive
#print axioms pack_product_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
