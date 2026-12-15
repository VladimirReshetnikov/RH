import IPRADerivations.Algebra.DividedPowers.SignedProductRows

/-! # The integer history solves the second-order theta system

The solution works at every truncation, including length zero,
and for any coefficient algebra with the modular laws. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem of_table_scale_num (b : ℕ) (x : PTm n) :
    ofTable c (jetScale c.q c.F c.N (num b) x) = (b : Carrier c) * ofTable c x := by
  induction b with
  | zero =>
    have h := of_table_scale_succ c zero x
    rw [show succ (zero : PTm n) = one from rfl, of_table_scale_one] at h
    rw [Nat.cast_zero]
    change ofTable c (jetScale _ _ _ zero x) = _
    linear_combination -h
  | succ b ih =>
    change ofTable c (jetScale _ _ _ (succ (num b)) x) = _
    rw [of_table_scale_succ, ih, Nat.cast_succ]
    ring

theorem integer_second_order (b : ℕ) (C : PTm n) :
    let col := fun f => integerColumn b f c.q c.F c.R c.S c.N C
    SecondOrderTheta c (constantTable c (pairImage c.q c.F c.R c.S C)) 0
      (col readX) (col readY) (col readV) (col readT) (b : Carrier c) := by
  intro col
  have start := integer_history_zero b (Γ := Γ) C c.N
  have first := fun f => integer_column_at b f c.q c.F c.R c.S c.N C zero (zero_le (Γ := Γ) c.N)
  have z := pair_image_zero c.q c.F c.R c.S (table_modulus_pos c)
  refine ⟨?_,?_,?_,?_,integer_slope_x c b C,?_,?_,?_⟩
  · exact (first readX).eqTrans ((pair_image_congr _ _ _ _ (readX_row start)).eqTrans z)
  · exact (first readY).eqTrans ((pair_image_congr _ _ _ _ (readY_row start)).eqTrans z)
  · exact (first readV).eqTrans ((pair_image_congr _ _ _ _ (readV_row start)).eqTrans z)
  · exact (first readT).eqTrans ((pair_image_congr _ _ _ _ (readT_row start)).eqTrans
      (pair_image_one _ _ _ _ c.hq c.hF c.hR))
  · refine (of_table_congr c (integer_diff_u b _ _ _ _ _ C c.hq c.hF c.hR)).trans ?_
    rw [of_table_add,of_table_add,of_table_scale_num,of_table_one,
      of_table_scale_num,of_table_mul,of_table_act,Nat.cast_ofNat]
    unfold col constantTable
    ring
  · rw [_root_.zero_add]
    exact integer_slope_v c b C
  · refine (of_table_congr c (integer_diff_t b _ _ _ _ _ C c.hq c.hF c.hR)).trans ?_
    rw [of_table_neg,of_table_mul,_root_.neg_mul]

#print axioms of_table_scale_num
#print axioms integer_second_order

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
