import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralRow
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonDeterminantNonzero
import IPRADerivations.Core.SignedLinearCombination
import IPRADerivations.Foundations.SignedTupleSum

/-! # The integral adjugate acting on functions of a unit residue

Use the row indexed by one. Mask its entries off the units once and
for all, independently of the function. Multiplication by a unit v
then samples the function at sv modulo N as s ranges over the row. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArithmetic (multiply subst_multiply)
open RationalIntegralAdjugate (adj subst_adj weight signedEntry subst_signedEntry
  signed_entry_mul signed_row_of_products)
open RationalIntegerNormalization (integerCode subst_integerCode integerCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e s v : PTm n}

def masked (N e s : PTm n) :=
  signedEntry (matrix N e) N one s * ZT.ofNat (eqb (gcd s N) one)
ipra_subst masked [subst_signedEntry,subst_matrix,ZT.subst_mul,ZT.subst_ofNat,↓Gcd.subst_gcd]

def actionData (N e v x : PTm n) := pairT N (pairT e (pairT v x))
ipra_subst actionData [subst_pairT]

def actionBody (f : ZB) : ZB := ZB.bundle (k := 3)
  (masked (var 1) (var 2) (var 0) * f.val (rem (var 0 * var 3) (var 1)) (var 4))

def action (f : ZB) (N e v x : PTm n) :=
  (actionBody f).sum N (actionData N e v x)
ipra_subst action [ZB.subst_sum,subst_actionData]

theorem action_at (f : ZB) (N e v x s : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((actionBody f).val s (actionData N e v x))
      (masked N e s * f.val (rem (s*v) N) x) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 3)
    (masked (var 1) (var 2) (var 0) * f.val (rem (var 0 * var 3) (var 1)) (var 4))
    s ![N,e,v,x]
  rw [ZT.subst_mul,subst_masked,ZB.subst_val] at h
  simp only [rem,subst_ap2,Syn.subst_var,Matrix.cons_val,PTm.subst_mul] at h
  exact h

def correctedBody : ZB := ZB.bundle (k := 1) (g (var 1) (var 2) (var 0))

theorem correctedBody_at (N e a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (correctedBody.val a (pairT N e)) (g N e a) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 1) (g (var 1) (var 2) (var 0)) a ![N,e]
  rw [subst_g] at h
  exact h

private theorem entry (e : PTm n) (hs : Γ ⊢[PRAAx] lt s N)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one) :
    Γ ⊢[PRAAx] cell (matrix N e) s v ≐
      integerCode (ZT.ofNat (eqb (gcd s N) one) * g N e (rem (s*v) N)) := by
  ipra_cases (eq_or_ne (gcd s N) one) as [us,off] with [hs,hv,uv]
  · refine (unit_entry e hs hv us uv).eqTrans (integerCode_congr ?_)
    ipra_lc -ZT.toZ _ (g N e (rem (s*v) N)) * natEq (eqb_of_eq us)
  · have ne : _ ⊢[PRAAx] neg (s ≐ v) :=
      .impI (off.wk.impE ((Gcd.congrGcd Prf.hyp0 (.eqRefl _)).eqTrans uv.wk))
    refine (padding_entry e hs hv (.orI₁ off)).eqTrans (integerCode_congr ?_)
    ipra_lc natEq (eqb_of_ne ne) - ZT.toZ _ (g N e (rem (s*v) N)) * natEq (eqb_of_ne off)

private theorem product_entry (large : Γ ⊢[PRAAx] le (num 6) N)
    (he : Γ ⊢[PRAAx] le one e) (hv : Γ ⊢[PRAAx] lt v N)
    (uv : Γ ⊢[PRAAx] gcd v N ≐ one) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] multiply (cell (adj (matrix N e) N) one s) (cell (matrix N e) s v) ≐
      integerCode ((actionBody correctedBody).val s (actionData N e v (pairT N e))) := by
  have hN : Γ ⊢[PRAAx] lt one N := le_trans (by ipra_le 4) large
  refine (signed_entry_mul (matrix_integral N e) (determinant_nonzero large he) hN hs
    (entry e hs hv uv)).eqTrans (integerCode_congr ?_)
  ipra_zlc [masked] -action_at (Γ := Γ) correctedBody N e v (pairT N e) s -
    ZT.toZ Γ (masked N e s) * correctedBody_at (Γ := Γ) N e (rem (s*v) N)

theorem action_corrected (large : Γ ⊢[PRAAx] le (num 6) N)
    (he : Γ ⊢[PRAAx] le one e) (hv : Γ ⊢[PRAAx] lt v N)
    (uv : Γ ⊢[PRAAx] gcd v N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (action correctedBody N e v (pairT N e))
      (ZT.ofNat (weight (matrix N e) N * eqb one v)) := by
  have hN : Γ ⊢[PRAAx] lt one N := le_trans (by ipra_le 4) large
  refine signed_row_of_products (actionBody correctedBody) (actionData N e v (pairT N e))
    (matrix_integral N e) (determinant_nonzero large he) hN hv ?_
  ipra_enter [hs] with [large,he,hv,uv] using [subst_cell,subst_adj,subst_matrix,subst_actionData,
    subst_pairT,subst_multiply,subst_integerCode,ZB.subst_val,↓Gcd.subst_gcd]
  exact product_entry large he hv uv hs

#print axioms subst_masked
#print axioms subst_action
#print axioms action_at
#print axioms correctedBody_at
#print axioms action_corrected

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
