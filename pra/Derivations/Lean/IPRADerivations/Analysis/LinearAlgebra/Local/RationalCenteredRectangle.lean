import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCenteredRecovery
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct

/-! # Finite words for signed integer matrices

Translate the entries by b and pack them in row order in base 2b+1.
The recovered entries have the same rational values even if the
original entries used noncanonical integer codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalMatrixSearch

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code_lt ev_curry_of_lt)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalColumnBudget (scalar subst_scalar)
open RationalColumnSearch (radix subst_radix shift subst_shift shift_lt recover)
open RationalDivision (subtract subst_subtract subtract_congr rationalEq_of_eq rationalEq_trans)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalKroneckerProduct (kron_lt_mul)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m r b i j : PTm n}

def inBoxRow (A i r b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    le (scalar (cell (Syn.shift A) (Syn.shift i) (var 0))) (Syn.shift b))

def inBox (A m r b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ inBoxRow (Syn.shift A) (var 0) (Syn.shift r) (Syn.shift b))

ipra_subst inBoxRow [subst_scalar,subst_cell]
ipra_subst inBox [subst_inBoxRow]

def count (m r b : PTm n) := pw (radix b) (m*r)

private def digit : PTm 2 :=
  let r := fstT (sndT (var 1))
  shift (sndT (sndT (var 1))) (cell (fstT (var 1)) (quo (var 0) r) (rem (var 0) r))

def index (A m r b : PTm n) :=
  FiniteSetExponential.code digit (m*r) (radix b) (pairT A (pairT r b))

private def reader : PTm 3 :=
  let r := fstT (var 2)
  let b := fstT (sndT (var 2))
  let k := sndT (sndT (var 2))
  subtract (natCode (dg (radix b) (r*var 0+var 1) k)) (natCode b)

def read (m r b k : PTm n) := table reader m r (pairT r (pairT b k))

ipra_subst count [pw,subst_radix]
ipra_subst index [FiniteSetExponential.code,subst_ap2,subst_radix,subst_pairT]
ipra_subst read [subst_table,subst_pairT]

theorem in_box_at (box : Γ ⊢[PRAAx] inBox A m r b)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] le (scalar (cell A i j)) b := by
  ipra_elim box at i with [hi] using [inBox,subst_inBoxRow]
    at j with [hj] using [inBoxRow,subst_scalar,subst_cell]

theorem index_lt (A m r b : PTm n) :
    Γ ⊢[PRAAx] lt (index A m r b) (count m r b) :=
  code_lt digit (Common.succ_pos (two*b)) _ _

theorem index_at (box : Γ ⊢[PRAAx] inBox A m r b)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] dg (radix b) (r*i+j) (index A m r b) ≐ shift b (cell A i j) := by
  have e : Γ ⊢[PRAAx] inst2 digit (r*i+j) (pairT A (pairT r b)) ≐
      shift b (cell A (quo (r*i+j) r) (rem (r*i+j) r)) := by
    ipra_eval [digit,subst_cell,subst_shift,quo,rem]
  have d := div_mod_unique_at (Common.pos_of_one_le (lt_of_le_of_lt (zero_le j) hj))
    (.eqRefl (r*i+j)) hj
  ipra_rw [d.andE₁,d.andE₂] at e using [subst_shift,subst_cell]
  have small := lt_congr e.eqSymm (.eqRefl _) (shift_lt (in_box_at box hi hj))
  exact (ev_curry_of_lt digit (Common.succ_pos (two*b)) (kron_lt_mul hi hj) small).eqTrans e

theorem read_at (b k : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (read m r b k) i j ≐ subtract (natCode (dg (radix b) (r*i+j) k)) (natCode b) := by
  ipra_table hi hj [reader,subst_subtract,subst_natCode,subst_radix,dg]

theorem read_index_at (z : Γ ⊢[PRAAx] integerRect A m r) (box : Γ ⊢[PRAAx] inBox A m r b)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rationalEq (cell (read m r b (index A m r b)) i j) (cell A i j) := by
  have e := (read_at b (index A m r b) hi hj).eqTrans
    (subtract_congr (natCode_congr (index_at box hi hj)) (.eqRefl _))
  exact rationalEq_trans (rationalEq_of_eq e) (recover (integer_at z hi hj) (in_box_at box hi hj))

theorem read_index (z : Γ ⊢[PRAAx] integerRect A m r) (box : Γ ⊢[PRAAx] inBox A m r b) :
    Γ ⊢[PRAAx] matEq (read m r b (index A m r b)) A m r := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [z,box] using [subst_integerRect,subst_inBox,subst_read,subst_index,
    subst_cell,subst_rationalEq]
  exact read_index_at z box hi hj

#print axioms in_box_at
#print axioms index_lt
#print axioms index_at
#print axioms read_at
#print axioms read_index_at
#print axioms read_index

end LeanProofs.IPRA.Analysis.RationalMatrixSearch
