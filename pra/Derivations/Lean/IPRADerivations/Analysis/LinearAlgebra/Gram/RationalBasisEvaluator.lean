import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNumerator
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralBasisTrace

/-! # Evaluation of an extended column by multiplication in the basis

The tensor coordinate h*k+j denotes the kth coordinate times the jth
basis vector. Its image is column k of the repeated multiplier for j. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalIntegralBlocks (integerRect integerBasis subst_integerBasis integerBasis_at
  integer_at integer_kron integer_identity)
open RationalKroneckerProduct (kron_lt_mul kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra (denominatorOf_congr)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E h : PTm n}

private def evalBody : PTm 3 :=
  let B := fstT (var 2)
  let u := fstT (sndT (var 2))
  let d := sndT (sndT (var 2))
  cell (blockMetric (entry B (rem (var 1) d)) u d) (var 0) (quo (var 1) d)

def evaluator (E u h : PTm n) :=
  table evalBody (u*h) ((u*h)*h) (pairT E (pairT u h))

ipra_subst evaluator [subst_table]

theorem evaluator_at (E u h i c : PTm n) (hi : Γ ⊢[PRAAx] lt i (u*h))
    (hc : Γ ⊢[PRAAx] lt c ((u*h)*h)) :
    Γ ⊢[PRAAx] cell (evaluator E u h) i c ≐
      cell (blockMetric (entry E (rem c h)) u h) i (quo c h) := by
  refine (table_lookup evalBody (u*h) ((u*h)*h) (pairT E (pairT u h)) i c hi hc).eqTrans ?_
  simp only [evalBody,subst_cell,subst_blockMetric,subst_entry,subst_fstT,subst_sndT,rem,quo,subst_ap2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw* [fst_pair,snd_pair] using [subst_cell,subst_blockMetric,subst_entry]

theorem evaluator_read (E u h i k j : PTm n) (hi : Γ ⊢[PRAAx] lt i (u*h))
    (hk : Γ ⊢[PRAAx] lt k (u*h)) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (evaluator E u h) i (h*k+j) ≐ cell (blockMetric (entry E j) u h) i k := by
  have hc := kron_lt_mul hk hj
  have qr := div_mod_unique_at (lt_factor_right hc) (.eqRefl (h*k+j)) hj
  refine (evaluator_at E u h i _ hi hc).eqTrans ?_
  ipra_rw [qr.andE₁,qr.andE₂] using [subst_cell,subst_blockMetric,subst_entry]

theorem evaluator_integer (u : PTm n) (basis : Γ ⊢[PRAAx] integerBasis E h) :
    Γ ⊢[PRAAx] integerRect (evaluator E u h) (u*h) ((u*h)*h) := by
  unfold integerRect integerRow
  ipra_enter [hi,hc] with [basis] using [subst_integerBasis,subst_evaluator,subst_cell,subst_denominatorOf]
  have j := (div_mod_at (x := var 0) (lt_factor_right hc)).andE₂
  have int := integer_kron (integer_identity (Syn.shift (Syn.shift u))) (integerBasis_at basis j)
  exact (denominatorOf_congr (evaluator_at _ _ _ _ _ hi hc)).eqTrans (integer_at int hi (kron_quo_lt hc))

#print axioms evaluator_read
#print axioms evaluator_integer

end LeanProofs.IPRA.Analysis.RationalSplitColumn
