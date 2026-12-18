import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde
import IPRADerivations.Core.EvalTactics

/-!
# A single Horner table for matrix coefficients and matrix nodes

The input polynomial has N coefficients Aᵢ. Each iteration reads a
coefficient in descending order into column zero. Every positive
column adds its previous left neighbor to its old value multiplied
on the right by the corresponding node. Row i starts at node i.
Column one is ordinary right Horner evaluation. Higher columns will
give the consecutive divided differences without dividing matrices.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open RationalBlockTriangular (zeroMat subst_zeroMat matAdd subst_matAdd)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i q : PTm n}

def args (m N x y : PTm n) := pairT (pairT m N) (pairT x y)
ipra_subst args

private def start (m N : PTm n) := table (zeroMat (var 2) (var 2)) (succ N) (succ N) m
ipra_subst start [subst_table]

private def update (A Y : PTm 2) (m N x y t P i q : PTm n) :=
  condVal (eqb q zero) (inst2 A (pred (monus N t)) x)
    (matAdd (cell P i (pred q)) (matMul (cell P i q) (inst2 Y (i+pred q) y) m m m) m m)
ipra_subst update [subst_condVal,subst_eqb,subst_inst2,subst_cell,subst_matAdd,subst_matMul]

private def body (A Y : PTm 2) : PTm 3 :=
  let a := fstT (var (n := 3) 2)
  let b := sndT (var (n := 3) 2)
  update A Y (fstT (fstT b)) (sndT (fstT b)) (fstT (sndT b)) (sndT (sndT b))
    (fstT a) (sndT a) (var 0) (var 1)

private def nextTable (A Y : PTm 2) (m N x y t P : PTm n) :=
  table (body A Y) (succ N) (succ N) (pairT (pairT t P) (args m N x y))
ipra_subst nextTable [subst_table,subst_args]

private def init : PTm 1 := start (fstT (fstT (var 0))) (sndT (fstT (var 0)))

private def step (A Y : PTm 2) : PTm 3 :=
  let b := var (n := 3) 2
  nextTable A Y (fstT (fstT b)) (sndT (fstT b)) (fstT (sndT b)) (sndT (sndT b)) (var 0) (var 1)

def state (A Y : PTm 2) (m N x y t : PTm n) :=
  ap2 (rec2 init (step A Y)) t (args m N x y)
ipra_subst state [subst_args]

def term (A Y : PTm 2) (m N x y t i q : PTm n) := cell (state A Y m N x y t) i q
ipra_subst term [subst_cell,subst_state]

private theorem state_zero (A Y : PTm 2) (m N x y : PTm n) :
    Γ ⊢[PRAAx] state A Y m N x y zero ≐ start m N := by
  ipra_eval [state,init,args,subst_start]

private theorem state_succ (A Y : PTm 2) (m N x y t : PTm n) :
    Γ ⊢[PRAAx] state A Y m N x y (succ t) ≐ nextTable A Y m N x y t (state A Y m N x y t) := by
  ipra_eval [state,step,args,subst_nextTable]

private theorem lookup (A Y : PTm 2) (m x y t P : PTm n)
    (hi : Γ ⊢[PRAAx] le i N) (hq : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] cell (nextTable A Y m N x y t P) i q ≐ update A Y m N x y t P i q := by
  refine Prf.eqTrans (table_lookup (body A Y) _ _ _ _ _ (Order.lt_succ_of_le hi)
    (Order.lt_succ_of_le hq)) ?_
  ipra_eval [body,args,subst_update]

theorem term_zero (A Y : PTm 2) (m x y : PTm n)
    (hi : Γ ⊢[PRAAx] le i N) (hq : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] term A Y m N x y zero i q ≐ zeroMat m m := by
  unfold term
  ipra_rw [state_zero] using [subst_cell]
  exact (table_lookup (zeroMat (var 2) (var 2)) _ _ m _ _ (Order.lt_succ_of_le hi)
    (Order.lt_succ_of_le hq)).eqTrans (by simp [subst_zeroMat]; exact .eqRefl _)

theorem term_base (A Y : PTm 2) (m x y t : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] term A Y m N x y (succ t) i zero ≐ inst2 A (pred (monus N t)) x := by
  unfold term
  ipra_rw [state_succ] using [subst_cell]
  exact (lookup _ _ _ _ _ _ _ hi (zero_le _)).eqTrans (condVal_one (eqb_of_eq (.eqRefl _)))

theorem term_succ (A Y : PTm 2) (m x y t : PTm n)
    (hi : Γ ⊢[PRAAx] le i N) (hq : Γ ⊢[PRAAx] lt q N) :
    Γ ⊢[PRAAx] term A Y m N x y (succ t) i (succ q) ≐
      matAdd (term A Y m N x y t i q)
        (matMul (term A Y m N x y t i (succ q)) (inst2 Y (i+q) y) m m m) m m := by
  unfold term
  ipra_rw [state_succ] using [subst_cell]
  refine Prf.eqTrans (lookup _ _ _ _ _ _ _ hi hq) ?_
  unfold update
  ipra_rw [pred_succ] using [subst_condVal,subst_cell,subst_inst2,subst_matAdd,subst_matMul]
  exact condVal_zero (eqb_of_ne (.impI (succ_ne_zero' _ Prf.hyp0)))

#print axioms term_zero
#print axioms term_base
#print axioms term_succ

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
