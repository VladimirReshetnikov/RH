import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassDyadic

/-! The p vertices are numbered 0 through p−1. Only the first p−1
columns are retained, so edges to the last vertex contribute unit
rows. Keep the full p by p grid of row indices and set t ≥ k to zero. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianRationalConjugation (point point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr signed_congr_parts
  signed_mul signed_add signed_canonical subst_signed)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open SpreadNeighborRepeatedColumns (offset_lt)

def before (i t : PTm n) := eqb (monus (succ i) t) zero

def difference (k t i : PTm n) := signed (eqb i k) (eqb i t)

def edge (k t i : PTm n) := sel (before t k) (difference k t i) qzero

def edgeBody : PTm 3 :=
  edge (quo (var 0) (var 2)) (rem (var 0) (var 2)) (var 1)

def incidence (m : PTm n) := table edgeBody (succ m*succ m) m (succ m)

ipra_subst before
ipra_subst difference [subst_signed]
ipra_subst edge [sel,subst_before,subst_difference,subst_qzero]
ipra_subst incidence [subst_table]

theorem entered (h : Γ ⊢[PRAAx] lt i t) : Γ ⊢[PRAAx] before i t ≐ one :=
  eqb_of_eq h

theorem later (h : Γ ⊢[PRAAx] le t i) : Γ ⊢[PRAAx] before i t ≐ zero :=
  eqb_of_ne (.impI (not_succ_le_self i _ (le_trans Prf.hyp0 h.wk)))

theorem update (i t : PTm n) :
    Γ ⊢[PRAAx] before i (succ t) ≐ before i t + eqb i t := by
  ipra_rcases lt_or_le i t as h | h
  · ipra_rw [entered (lt_of_lt_of_le h (le_succ_self t)),entered h,eqb_of_ne (Common.ne_of_lt h)]
    ipra_ring
  · ipra_rcases lt_or_eq_of_le h as g | g with [h]
    · ipra_rw [later g,later h,eqb_of_ne (Order.ne_symm (Common.ne_of_lt g))]
      ipra_ring
    · ipra_rw [later h,eqb_of_eq g.eqSymm,g,entered (le_refl (succ i))] using [subst_before]
      ipra_ring

theorem coincident (i j k : PTm n) :
    Γ ⊢[PRAAx] eqb i j * eqb i k ≐ eqb i k * eqb j k := by
  ipra_rcases eq_or_ne i k as e | e
  · ipra_rw [eqb_of_eq e,e,one_mul,Common.mul_one_right]
    ipra_rcases eq_or_ne k j as v | v
    · exact (eqb_of_eq v).eqTrans (eqb_of_eq v.eqSymm).eqSymm
    · exact (eqb_of_ne v).eqTrans (eqb_of_ne (Order.ne_symm v)).eqSymm
  · ipra_rw [eqb_of_ne e]
    ipra_ring

theorem incidence_at (hk : Γ ⊢[PRAAx] lt k (succ m)) (ht : Γ ⊢[PRAAx] lt t (succ m))
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (incidence m) (succ m*k+t) i ≐ edge k t i := by
  have e := div_mod_unique_at (q := k) (Common.pos_of_one_le (Common.one_le_succ m))
    (.eqRefl _) ht
  refine (table_lookup edgeBody _ _ _ _ _ (offset_lt ht hk) hi).eqTrans ?_
  ipra_eval [edgeBody,subst_edge]
  ipra_rw [e.andE₁,e.andE₂] using [subst_edge]

theorem product (k t i j : PTm n) (u : Γ ⊢[PRAAx] lt t k) :
    Γ ⊢[PRAAx] qmul (point (edge k t i)) (edge k t j) ≐
      signed (eqb i k*eqb j k+eqb i t*eqb j t) (eqb i k*eqb j t+eqb i t*eqb j k) := by
  have e (l : PTm n) : Γ ⊢[PRAAx] edge k t l ≐ difference k t l := sel_one (entered u)
  exact (qmul_congr ((point_congr (e i)).eqTrans (point_embed _)) (e j)).eqTrans (signed_mul _ _ _ _)

#print axioms update
#print axioms coincident
#print axioms incidence_at
#print axioms product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
