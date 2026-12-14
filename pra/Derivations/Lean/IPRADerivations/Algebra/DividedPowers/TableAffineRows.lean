import IPRADerivations.Foundations.FixedSequence
import IPRADerivations.Algebra.DividedPowers.TableFinite
import IPRADerivations.Algebra.DividedPowers.TableCoefficient

/-! # Fixed coefficient arrays affine in one ring element

A row (m,k) encodes mW + k for a natural multiplier and a signed
integer offset. Literal zero and one give the actual coefficient
codes for the additive and multiplicative identities. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.MasterCertificate (fixedSequence fixed_sequence_at)

private def integerRow (q F R S : PTm n) : ℤ → PTm n
  | .ofNat 0 => coeffZero q F
  | .ofNat 1 => coeffUnit q F R S
  | .ofNat (m+2) => coeffScale q F (num (m+2)) (coeffUnit q F R S)
  | .negSucc m => coeffScale q F (pred q) (coeffScale q F (num (m+1)) (coeffUnit q F R S))

private def affineRow (q F R S W : PTm n) (r : ℕ × ℤ) : PTm n :=
  if r.1 = 0 then integerRow q F R S r.2
  else coeffAdd q F (coeffScale q F (num r.1) W) (integerRow q F R S r.2)

def affineTable (q F R S W : PTm n) (r : ℕ → ℕ × ℤ) (d : ℕ) : PTm n :=
  fixedSequence (fun j => affineRow q F R S W (r j)) (d+1)

omit [ModularCoefficients] in
@[simp] theorem subst_affineTable {m : ℕ} (σ : Fin n → PTm m) (q F R S W : PTm n)
    (r : ℕ → ℕ × ℤ) (d : ℕ) :
    Syn.subst σ (affineTable q F R S W r d) =
      affineTable (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S) (Syn.subst σ W) r d := by
  unfold affineTable
  rw [Foundations.MasterCertificate.subst_fixedSequence]
  congr 1
  funext j
  have h (z : ℤ) : Syn.subst σ (integerRow q F R S z) =
      integerRow (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S) z := by
    match z with
    | .ofNat 0 | .ofNat 1 | .ofNat (_+2) | .negSucc _ =>
      simp [integerRow,subst_coeffZero,subst_coeffScale,subst_coeffUnit]
  unfold affineRow
  split <;> simp [h,subst_coeffAdd,subst_coeffScale]

omit [ModularCoefficients] in
theorem affine_zero_at_zero (q F R S W : PTm n) (r : ℕ → ℕ × ℤ) (d : ℕ) (h : r 0 = (0,0)) :
    Γ ⊢[PRAAx] entry (affineTable q F R S W r d) zero ≐ coeffZero q F := by
  have first := fixed_sequence_at (Γ := Γ)
    (fun j => affineRow q F R S W (r j)) (Nat.zero_lt_succ d)
  rw [h] at first
  exact first

omit [ModularCoefficients] in
theorem affine_unit_at_zero (q F R S W : PTm n) (r : ℕ → ℕ × ℤ) (d : ℕ) (h : r 0 = (0,1)) :
    Γ ⊢[PRAAx] entry (affineTable q F R S W r d) zero ≐ coeffUnit q F R S := by
  have first := fixed_sequence_at (Γ := Γ)
    (fun j => affineRow q F R S W (r j)) (Nat.zero_lt_succ d)
  rw [h] at first
  exact first

theorem constant_table_scale_num (m : ℕ) (W : PTm n) :
    constantTable c (coeffScale c.q c.F (num m) W) = (m : Carrier c) * constantTable c W := by
  cases m with
  | zero =>
    have h := of_table_const_scale_succ c zero W
    rw [show succ (zero : PTm n) = one from rfl, of_table_const_scale_one] at h
    rw [Nat.cast_zero]
    change ofTable c (jetConst _ _ _ (coeffScale _ _ zero W)) = _
    linear_combination -h
  | succ m =>
    rw [Nat.cast_succ]
    exact of_table_const_scale_num_succ c W m

private theorem integer_value (z : ℤ) :
    constantTable c (integerRow c.q c.F c.R c.S z) = (z : Carrier c) := by
  match z with
  | .ofNat 0 =>
    change _ = ((0 : ℤ) : Carrier c)
    rw [Int.cast_zero]
    exact constant_table_zero c
  | .ofNat 1 =>
    change _ = ((1 : ℤ) : Carrier c)
    rw [Int.cast_one]
    exact constant_table_one c
  | .ofNat (m+2) =>
    rw [integerRow,constant_table_scale_num,constant_table_one,_root_.mul_one]
    exact (Int.cast_natCast (m+2)).symm
  | .negSucc m =>
    rw [integerRow]
    refine (of_table_const_neg c _).trans ?_
    change -constantTable c (coeffScale c.q c.F (num (m+1)) (coeffUnit c.q c.F c.R c.S)) = _
    rw [constant_table_scale_num,constant_table_one,_root_.mul_one,Int.cast_negSucc]

theorem affine_row_value (W : PTm n) (r : ℕ → ℕ × ℤ) (d i : ℕ) (hi : i ≤ d) :
    rowValue c (affineTable c.q c.F c.R c.S W r d) i =
      ((r i).1 : Carrier c) * constantTable c W + ((r i).2 : Carrier c) := by
  refine (constant_table_congr c (fixed_sequence_at
    (fun j => affineRow c.q c.F c.R c.S W (r j)) (Nat.lt_succ_of_le hi))).trans ?_
  unfold affineRow
  split
  · rename_i h
    rw [integer_value,h,Nat.cast_zero]
    ring
  · rw [constant_table_add, constant_table_scale_num, integer_value]

#print axioms subst_affineTable
#print axioms affine_zero_at_zero
#print axioms affine_unit_at_zero
#print axioms constant_table_scale_num
#print axioms affine_row_value

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
