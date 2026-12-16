import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralBasisTrace

/-! # The pairing given by a fixed coefficient of a product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open RationalDeterminantPrimeIntegral (integerMatrix integerRow)
open RationalIntegralBlocks (integerBasis subst_integerBasis integerBasis_at integer_at)
open RationalMatrixAlgebra (denominatorOf_congr)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E h t : PTm n}

private def coefficientBody : PTm 3 :=
  cell (entry (fstT (var 2)) (var 0)) (sndT (var 2)) (var 1)

def coefficientPair (E t h : PTm n) := table coefficientBody h h (pairT E t)

ipra_subst coefficientPair [subst_table,subst_pairT]

theorem coefficientPair_at (E t h i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (coefficientPair E t h) i j ≐ cell (entry E i) t j := by
  refine (table_lookup coefficientBody h h (pairT E t) i j hi hj).eqTrans ?_
  simp only [coefficientBody,subst_cell,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw [fst_pair E t,snd_pair E t] using [subst_cell,subst_entry]

theorem integer_coefficientPair (basis : Γ ⊢[PRAAx] integerBasis E h)
    (ht : Γ ⊢[PRAAx] lt t h) : Γ ⊢[PRAAx] integerMatrix (coefficientPair E t h) h := by
  unfold integerMatrix integerRow
  ipra_enter [hi,hj] with [basis,ht] using [subst_cell,subst_denominatorOf,subst_integerBasis,
    subst_coefficientPair]
  exact (denominatorOf_congr (coefficientPair_at _ _ _ _ _ hi hj)).eqTrans
    (integer_at (integerBasis_at basis hi) ht hj)

#print axioms coefficientPair_at
#print axioms integer_coefficientPair

end LeanProofs.IPRA.Analysis.RationalMetricGraph
