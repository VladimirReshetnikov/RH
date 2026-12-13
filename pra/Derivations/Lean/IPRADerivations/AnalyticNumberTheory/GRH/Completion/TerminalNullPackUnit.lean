import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackPower

/-! The searched packet unit reduces to one in the prime residue
field at every precision. Use its certified action on the word one. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector
  pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_action_digit (p D S H Y j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] lt j D) :
    let P := liftPacket p D S H
    let C := liftTensor p D H
    Γ ⊢[PRAAx] coef p (packResidueVector p D
      (productVector (modulus P) (productTable P C) (width P) (unitVector P) Y)) j ≐
      coef p (packResidueVector p D Y) j := by
  intro P C
  let q := pw p (succ H)
  let F := prescribedMonicWord p (succ H) D
  have pos := le_trans Common.one_le_two hp.andE₁
  have qge : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  have fit : Γ ⊢[PRAAx] lt F (pw q D) :=
    lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two qge)
  have unit := raw_packet_tensor_unit_certified q D C S
    (monic_tensor_unit_search_succeeds q D F qge hD fit)
  have hq := lift_positive p D S H hp
  have read := certified_left_unit_at P C (unitWord P) Y j hq unit
    (lt_congr (.eqRefl _) (lift_fields p D S H).andE₂.eqSymm hj)
  exact (pack_residue_vector_at p D _ j pos hj).eqTrans
    ((congrAp2 remF read (.eqRefl p)).eqTrans
      ((rem_of_multiple_precision _ p _ _ hq pos (lift_multiple p D S H)).eqTrans
        (pack_residue_vector_at p D Y j pos hj).eqSymm))

private theorem unit_action (p D S H Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    let P := liftPacket p D S H
    let C := liftTensor p D H
    Γ ⊢[PRAAx] packResidueVector p D
      (productVector (modulus P) (productTable P C) (width P) (unitVector P) Y) ≐
      packResidueVector p D Y := by
  dsimp only
  have pos := le_trans Common.one_le_two hp.andE₁
  refine word_ext pos (pack_residue_vector_lt p D _ pos) (pack_residue_vector_lt p D _ pos) ?_
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have hp' : Δ ⊢[PRAAx] prime (Syn.shift p) := by
    simpa only [Δ,Syn.shift,Fm.shift,Fermat.subst_prime] using hp.shift.wk (ψ := lt (var 0) (Syn.shift D))
  simpa only [Δ,Syn.shift,subst_packResidueVector,subst_productVector,subst_liftPacket,
    subst_liftTensor,HeckeColengthPackedProducts.subst_productTable,unitVector,residueWordVector,
    subst_digitRows,modulus,width,unitWord,subst_fstT,subst_sndT] using
    unit_action_digit (Syn.shift p) (Syn.shift D) (Syn.shift S) (Syn.shift H)
      (Syn.shift Y) (var 0) hp' (Order.shift_one_le hD).wk Prf.hyp0

theorem pack_unit_lift (p D S H : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] packResidueVector p D (unitVector (liftPacket p D S H)) ≐ one := by
  let P := liftPacket p D S H
  let U := unitVector P
  let Y := residueWordVector p D one
  have field := WordField.first_valid hp hD
  have right := WordField.right_one field (pack_residue_vector_lt p D U (WordField.pos field))
  have y := pack_decode p D one hp (WordField.identity field).andE₁
  have prod := (pack_product_lift p D S H U Y hp hD).eqSymm.eqTrans
    ((unit_action p D S H Y hp hD).eqTrans y)
  ipra_rw [y] at prod using [WordField.subst_mul]
  exact right.eqSymm.eqTrans prod

theorem pack_unit (p D S : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] packResidueVector p D (unitVector (packet p D S)) ≐ one :=
  pack_unit_lift p D S zero hp hD

#print axioms pack_unit_lift
#print axioms pack_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
