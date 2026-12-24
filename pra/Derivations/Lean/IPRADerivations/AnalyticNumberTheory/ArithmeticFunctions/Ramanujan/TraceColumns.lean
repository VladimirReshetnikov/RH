import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.JordanQuotient
import IPRADerivations.Core.SignedLinearCombination
import IPRADerivations.Foundations.SignedBalancedSums

/-! # The frequency and divisor indices of a signed Ramanujan trace

Each row sums to the input value times a Ramanujan sum. In a column
the signed weight is fixed and the remaining mask selects multiples
of the complementary divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceColumns

open_ipra
open JordanTotient (quotientRows quotient_at_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N d : PTm n}

def parts : ZB := ⟨partBody true,partBody false⟩

private def product (Y : ZB) : ZT 3 :=
  Y.val (var 0) (var 2) * parts.val (var 1) (pairT (var 2) (var 0))

def rectangle (Y : ZB) : ZB3 := ⟨(product Y).pos,(product Y).neg⟩

theorem rectangle_at (Y : ZB) (N a d : PTm n) :
    (rectangle Y).val a d N = Y.val a N * parts.val d (pairT N a) := by
  change (product Y).subst ![a,d,N] = _
  simp only [product,ZT.subst_mul,ZB.subst_val,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rfl

theorem row_value (Y : ZB) (N a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((rectangle Y).rows.val a (pairT (succ N) N)) (Y.val a N * signed N a) := by
  apply ZT.derive
  rw [ZT.toZ_eq ((rectangle Y).rows_val (Γ := Γ) a (succ N) N),ZT.toZ_mul]
  refine ZB.toZ_sum_scale (rectangle Y).rowBody parts (Y.val a N) (succ N)
    (pairT a N) (pairT N a) ?_
  ipra_enter [_hd] using [ZB.subst_val]
  ipra_scope d sh Δ
  have r := (rectangle Y).rowBody_val (Γ := Δ) (sh a) d (sh N)
  rw [rectangle_at] at r
  exact r

def columnWeight (N d : PTm n) : ZT n := ⟨weight true true N d,weight true false N d⟩
ipra_subst columnWeight [ZT.subst,subst_weight]

private theorem parts_value (N a d : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (parts.val d (pairT N a))
      (columnWeight N d * ZT.ofNat (eqb (rem a (quo N d)) zero)) := by
  have h : Γ ⊢[PRAAx] ZT.eq (parts.val d (pairT N a))
      ⟨contribution true N a d,contribution false N a d⟩ :=
    ZT.eq_of_parts (part_at true N a d) (part_at false N a d)
  ipra_zlc [columnWeight,weight,ite_true,contribution,amount] h

theorem cell_value (Y : ZB) (N a d : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((rectangle Y).colBody.val a (pairT d N))
      (columnWeight N d * ZT.ofNat (eqb (rem a (quo N d)) zero) * Y.val a N) := by
  have h := (rectangle Y).colBody_val (Γ := Γ) a d N
  rw [rectangle_at] at h
  ipra_zlc h + ZT.toZ Γ (Y.val a N) * parts_value (Γ := Γ) N a d

theorem jordan_term (e : ℕ) (N d : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((quotientRows (e+1)).val d N)
      (columnWeight N d * ZT.ofNat (pw (quo N d) (num e))) := by
  have h : Γ ⊢[PRAAx] ZT.eq ((quotientRows (e+1)).val d N)
      ⟨weight true true N d * pw (period true N d) (num e),
       weight true false N d * pw (period true N d) (num e)⟩ :=
    ZT.eq_of_parts (quotient_at_succ true e N d) (quotient_at_succ false e N d)
  ipra_zlc [columnWeight,period,ite_true] h

theorem weight_zero_index (N : PTm n) (hd : Γ ⊢[PRAAx] d ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq (columnWeight N d) (ZT.ofNat zero) :=
  ZT.eq_of_parts (mul_eq_zero_of_left (coefficient_zero_index true N d hd))
    (mul_eq_zero_of_left (coefficient_zero_index false N d hd))

theorem weight_nondivisor (h : Γ ⊢[PRAAx] neg (rem N d ≐ zero)) :
    Γ ⊢[PRAAx] ZT.eq (columnWeight N d) (ZT.ofNat zero) :=
  ZT.eq_of_parts (mul_eq_zero_of_left (coefficient_nondivisor true N d h))
    (mul_eq_zero_of_left (coefficient_nondivisor false N d h))

private theorem zero_cell (Y : ZB) (a : PTm n)
    (hW : Γ ⊢[PRAAx] ZT.eq (columnWeight N d) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq ((rectangle Y).colBody.val a (pairT d N)) (ZT.ofNat zero) := by
  ipra_zlc cell_value (Γ := Γ) Y N a d + (𝔞 (eqb (rem a (quo N d)) zero) * ZT.toZ Γ (Y.val a N)) * hW

theorem column_zero (Y : ZB) (hW : Γ ⊢[PRAAx] ZT.eq (columnWeight N d) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq ((rectangle Y).cols.val d (pairT N N)) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [ZT.toZ_eq ((rectangle Y).cols_val (Γ := Γ) d N N),ZT.toZ_ofNat,Q.mk_zero,map_zero]
  apply ZB.toZ_sum_zero_of_all
  ipra_enter [_ha] with [hW] using [ZB.subst_val,subst_columnWeight,ZT.subst_eq,ZT.subst_ofNat]
  exact zero_cell Y _ hW

#print axioms rectangle_at
#print axioms row_value
#print axioms subst_columnWeight
#print axioms cell_value
#print axioms jordan_term
#print axioms weight_zero_index
#print axioms weight_nondivisor
#print axioms column_zero

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceColumns
