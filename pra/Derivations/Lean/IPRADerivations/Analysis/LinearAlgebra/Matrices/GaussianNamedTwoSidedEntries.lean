import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedTwoSidedAction

/-! # Reading a scaled two-sided matrix product at one phase

With k = (a·C+c)·m+j, every factor uses phase j. The left
matrix sums over the input row index and the transposed right
matrix sums over the input column index. All lookups are equalities
of the data supplied to the named linear forms. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedTwoSidedEntries

open_ipra

open LeanProofs.IPRA.Combinatorics.AxisIndex (flat)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianNamedAxisAction (line lineData line_at lineInputs output_at address)
open GaussianNamedTwoSidedAction (scaled left output)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowData (N b a i j p x y : PTm n) :=
  GaussianNamedLinearForm.data N (lineData N b a j x) (pairT i (entry y p))

private theorem at_phase (N b m a i j p x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j b) (hp : Γ ⊢[PRAAx] rem j m ≐ p) :
    Γ ⊢[PRAAx] inst2 address (flat N b a i j) (GaussianNamedAxisAction.data N N b m x y) ≐
      rowData N b a i j p x y := by
  refine (output_at N N b m a i j x y hi hj).eqTrans ?_
  unfold lineInputs rowData
  refine (GaussianNamedMatrixAction.address_at _ _ _ _).eqTrans ?_
  ipra_rw [hp] using [GaussianNamedLinearForm.subst_data,subst_entry]

private theorem phase (j m : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rem j m ≐ j :=
  (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)) hj).andE₂

private theorem column_index (R C m a c j : PTm n) :
    Γ ⊢[PRAAx] flat R (C*m) zero a (c*m+j) ≐ flat C m a c j := by
  unfold flat
  ipra_ring

private theorem scalar_index (C m a c j : PTm n) :
    Γ ⊢[PRAAx] flat one m (a*C+c) zero j ≐ flat C m a c j := by
  unfold flat
  ipra_ring

theorem scalar_at (C m a c j x y : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] inst2 address (flat C m a c j) (scaled m x y) ≐
      rowData one m (a*C+c) zero j j x (fstT y) :=
  (congrInst2 address (scalar_index C m a c j).eqSymm (.eqRefl _)).eqTrans
    (at_phase one m m _ _ _ _ x _ (Common.one_le_succ zero) hj (phase _ _ hj))

theorem left_at (R C m a c j x y : PTm n)
    (ha : Γ ⊢[PRAAx] lt a R) (hc : Γ ⊢[PRAAx] lt c C) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] inst2 address (flat C m a c j) (left R C m x y) ≐
      rowData R (C*m) zero a (c*m+j) j (scaled m x y) (fstT (sndT y)) := by
  have hp := (div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj))
    (congrAdd (mul_comm c m) (.eqRefl j)) hj).andE₂
  exact (congrInst2 address (column_index R C m a c j).eqSymm (.eqRefl _)).eqTrans
    (at_phase R (C*m) m _ _ _ _ _ _ ha (Order.mul_add_lt_mul hc hj) hp)

theorem right_at (R C m a c j x y : PTm n)
    (hc : Γ ⊢[PRAAx] lt c C) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] inst2 address (flat C m a c j) (output R C m x y) ≐
      rowData C m a c j j (left R C m x y) (sndT (sndT y)) :=
  at_phase C m m _ _ _ _ _ _ hc hj (phase _ _ hj)

theorem scalar_input (t : PTm 2) (C m a c j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (line t) zero (lineData one m (a*C+c) j x) ≐ inst2 t (flat C m a c j) x :=
  (line_at t one m (a*C+c) zero j x).eqTrans (congrInst2 t (scalar_index C m a c j) (.eqRefl x))

theorem column_input (t : PTm 2) (R C m a c j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (line t) a (lineData R (C*m) zero (c*m+j) x) ≐ inst2 t (flat C m a c j) x :=
  (line_at t R (C*m) zero a (c*m+j) x).eqTrans (congrInst2 t (column_index R C m a c j) (.eqRefl x))

theorem row_input (t : PTm 2) (C m a c j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (line t) c (lineData C m a j x) ≐ inst2 t (flat C m a c j) x :=
  line_at t C m a c j x

#print axioms scalar_at
#print axioms left_at
#print axioms right_at
#print axioms scalar_input
#print axioms column_input
#print axioms row_input

end LeanProofs.IPRA.Analysis.GaussianNamedTwoSidedEntries
