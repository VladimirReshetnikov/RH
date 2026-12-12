import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMetricPayment

/-! Compile an arbitrary matrix code to a unitriangular factor.
The strict upper triangle is read unchanged. A nonzero flag
transposes the result, so both triangular directions are available.
No correctness assumptions on the input code are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisVolume

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborTriangularBasis (upper subst_upper triangular)
open SpreadNeighborPadding (flag_off)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i j : PTm n}

def unitBody : PTm 2 :=
  let i := fstT (var 1)
  let j := var 0
  sel (eqb (monus (succ j) (succ i)) zero) (delta i j) (cell (sndT (var 1)) i j)

def unitUpper (X N : PTm n) := table unitBody N X

def factor (d N : PTm n) :=
  let U := unitUpper (sndT d) N
  sel (eqb (fstT d) zero) U (transpose U N N)

ipra_subst unitUpper [subst_table]
ipra_subst factor [sel,subst_unitUpper,subst_transpose]

theorem read_unit (X : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (unitUpper X N) i j ≐
      sel (eqb (monus (succ j) (succ i)) zero) (delta i j) (cell X i j) := by
  refine (at_cell unitBody _ hi hj).eqTrans ?_
  ipra_eval [unitBody,sel,subst_delta,subst_cell]

theorem strict_entry (X : PTm n) (h : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (unitUpper X N) i j ≐ cell X i j :=
  (read_unit X (lt_of_lt_of_le h (le_of_lt hj)) hj).eqTrans (sel_zero (flag_off h))

theorem upper_at (X : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j (succ i)) :
    Γ ⊢[PRAAx] cell (unitUpper X N) i j ≐ delta i j :=
  (read_unit X hi (le_trans hj hi)).eqTrans (sel_one (eqb_of_eq hj))

theorem unit_upper (X N : PTm n) : Γ ⊢[PRAAx] upper (unitUpper X N) N := by
  ipra_enter [hi,hj] using [subst_unitUpper,subst_cell,subst_delta]
  exact upper_at _ hi hj

theorem lower (X N : PTm n) :
    Γ ⊢[PRAAx] upper (transpose (transpose (unitUpper X N) N N) N N) N := by
  ipra_enter [hi,hj] using [subst_unitUpper,subst_cell,subst_delta,subst_transpose]
  have a := le_trans hj hi
  exact (transpose_lookup _ _ _ _ _ hi a).eqTrans
    ((transpose_lookup _ _ _ _ _ a hi).eqTrans (upper_at _ hi hj))

theorem factor_valid (d N : PTm n) : Γ ⊢[PRAAx] triangular (factor d N) N := by
  unfold triangular factor
  dsimp only
  ipra_rcases eq_or_ne (fstT d) zero as h | h
  · apply Prf.orI₁
    ipra_rw [sel_one (eqb_of_eq h)] using [subst_upper]
    exact unit_upper _ _
  · apply Prf.orI₂
    ipra_rw [sel_zero (eqb_of_ne h)] using [subst_upper,subst_transpose]
    exact lower _ _

#print axioms strict_entry
#print axioms factor_valid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisVolume
