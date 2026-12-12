import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLastUnit

/-! Appending an identity on the right of a block diagonal matrix
preserves its determinant. Apply the last-unit calculation to
each principal square of the actual padded table. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalFiberVandermonde (subst_delta)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadNeighborPadding (pad subst_pad pad_block outer_row)
open SpreadNeighborDeterminantPull (congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N k : PTm n}

theorem outer (X : PTm n) (h : Γ ⊢[PRAAx] le M k) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] lastUnit (pad X M N) k := by
  ipra_enter [hi] with [h,hk] using [subst_pad,subst_cell,subst_delta]
  exact outer_row _ hk (le_trans hi hk) h

theorem prefixes (X : PTm n) (h : Γ ⊢[PRAAx] le (M+k) N) :
    Γ ⊢[PRAAx] scalarDet (pad X M N) (M+k) ≐ scalarDet X M := by
  ipra_induct_upto k (trivial) using [subst_pad,subst_scalarDet]
  · ipra_rw [add_zero] using [subst_scalarDet]
    exact SpreadNeighborDeterminantPull.congr (pad_block _ (le_trans (le_add_right _ _) h)).andE₁
  · ipra_step [ih,hj] with [h] using [subst_pad,subst_scalarDet]
    ipra_rw [add_succ] using [subst_scalarDet]
    exact (last (outer _ (le_add_right _ _) (by ipra_le sl h + sl hj))).eqTrans ih

theorem at_size (X : PTm n) (e : Γ ⊢[PRAAx] M ≐ N) :
    Γ ⊢[PRAAx] scalarDet X M ≐ scalarDet X N := by
  ipra_rw [e] using [subst_scalarDet]

theorem padded (X : PTm n) (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] scalarDet (pad X M N) N ≐ scalarDet X M := by
  have e := eq_add_of_le h
  have a := prefixes X (le_congr e (.eqRefl _) (le_refl N))
  exact (at_size _ e).eqTrans a

#print axioms padded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant
