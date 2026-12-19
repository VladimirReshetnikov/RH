import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOptimalScale
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedLocal
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.EvalTactics

/-! # One signed multiplier for a family of polynomial address tables

A family of address tables reads coefficient lists from a shared list.
Each address is reduced modulo one more than the list length. Flatten
the three indices into one row so the matrix multiplier takes account
of exactly the coefficients read by this family. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalAddressScale

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalLocalInversion (scaleMat_at)
open RationalMatrixAlgebra (integralRect_at)
open RationalMatrixValuation (pivotEntry subst_pivotEntry integral_optimalScale)
open RationalPrimeValuation (value ratio subst_value subst_ratio)
open RationalWeightedLocal (weighted coefficients subst_weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d h k t i j : PTm n}
variable (f : PTm 2) (L m y : PTm n)

def read (L b : PTm n) := entry L (rem b (succ (length L)))

private def body (f : PTm 2) : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let w := quo (var 0) (sndT b)
  let U := inst2 f (quo w (fstT b)) (sndT a)
  entry (read (fstT a) (cell U (rem w (fstT b)) (rem (var 0) (sndT b)))) (var 1)

def matrix (d h k : PTm n) :=
  table (body f) (d*h*k) m (pairT (pairT L y) (pairT h k))

def exponent (p d h k : PTm n) :=
  -(value p (pivotEntry p (matrix f L m y d h k) (d*h*k) m))

def weight (p d h k : PTm n) :=
  let s := exponent f L m y p d h k
  ratio p s.pos s.neg

ipra_subst read [subst_entry,subst_length]
ipra_subst matrix
ipra_subst exponent [subst_pivotEntry,subst_value]
ipra_subst weight [subst_ratio]

theorem matrix_at {u : PTm n} (ht : Γ ⊢[PRAAx] lt t d) (hi : Γ ⊢[PRAAx] lt i h)
    (hj : Γ ⊢[PRAAx] lt j k) (hu : Γ ⊢[PRAAx] lt u m) :
    Γ ⊢[PRAAx] cell (matrix f L m y d h k) ((t*h+i)*k+j) u ≐
      entry (read L (cell (inst2 f t y) i j)) u := by
  have a := BlockSum.qr_block (i := t*h+i) (Common.pos_of_one_le
    (le_trans (Common.one_le_succ _) hj)) hj
  have b := BlockSum.qr_block (i := t) (Common.pos_of_one_le
    (le_trans (Common.one_le_succ _) hi)) hi
  refine (table_lookup (body f) _ _ _ _ _
    (Order.mul_add_lt_mul (Order.mul_add_lt_mul ht hi) hj) hu).eqTrans ?_
  simp only [body, subst_entry, subst_read, subst_cell, subst_inst2, quo, rem, subst_ap2,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have left := fst_pair (Γ := Γ) (pairT L y) (pairT h k)
  have right := snd_pair (Γ := Γ) (pairT L y) (pairT h k)
  have w := (congrAp2 quoF (.eqRefl ((t*h+i)*k+j)) right.sndE).eqTrans a.andE₁
  have idx := (congrAp2 quoF w right.fstE).eqTrans b.andE₁
  have row := (congrAp2 remF w right.fstE).eqTrans b.andE₂
  have col := (congrAp2 remF (.eqRefl ((t*h+i)*k+j)) right.sndE).eqTrans a.andE₂
  have addr := RationalMatrixAlgebra.cell_congr (congrInst2 f idx left.sndE) row col
  have decoded := entry_congr left.fstE (congrAp2 remF addr (congrSucc (congrFst left.fstE)))
  exact entry_congr decoded (.eqRefl u)

theorem paid (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] lt t d)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] coefficients p (weight f L m y p d h k) (read L (cell (inst2 f t y) i j)) m := by
  unfold coefficients
  ipra_enter [hu] with [hp,ht,hi,hj] using [subst_prime,subst_weighted,subst_weight,
    subst_read,subst_cell,subst_entry]
  ipra_scope u sh Δ shifting [p,d,h,k,t,i,j,L,m,y]
  have hw := Order.mul_add_lt_mul (Order.mul_add_lt_mul ht hi) hj
  have a := integral_optimalScale (matrix f L' m' y' d' h' k') (d'*h'*k') m' hp
  have b := integralRect_at a hw hu
  have e := (scaleMat_at (weight f L' m' y' p' d' h' k') _ _ _ _ _ hw hu).eqTrans
    (RationalAlgebra.multiply_congr (.eqRefl _) (matrix_at f L' m' y' ht hi hj hu))
  exact RationalMatrixAlgebra.integral_congr (.eqRefl p') e b

#print axioms matrix_at
#print axioms paid

end LeanProofs.IPRA.Analysis.RationalAddressScale
