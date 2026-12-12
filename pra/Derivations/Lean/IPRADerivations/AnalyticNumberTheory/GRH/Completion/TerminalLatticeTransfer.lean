import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeRow

/-! A single matrix relation on the unit basis supplies the same
relation on every intermediate basis of the joint lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open TerminalIndexedMatrix (mul lift assoc get subst_mul subst_lift)
open TerminalIndexedColumn (equal subst_equal)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexedLattice (walk subst_walk)
open TerminalCrossScalar (rows subst_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def aligned (A B m i k : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift B) (Syn.shift k) (var 0))

private theorem times (A B H m i k : PTm n) (h : Γ ⊢[PRAAx] aligned A B m i k)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (mul A H m) i zero ≐ cell (mul B H m) k zero := by
  have hm := le_trans (Common.one_le_succ i) hi
  refine (right_map_cell _ _ _ _ _ _ _ hi hm).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hk hm).eqSymm)
  unfold scalarDot
  ipra_qsum_congr [hj]
  have e := h.allOpen.wk.impE hj
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr e (.eqRefl _)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

private theorem matched (X B m i k : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] aligned (lift (fiber X B m k) m)
      (mul (transpose (lift B m) m m) (lift (row X m i) m) m) m i k := by
  unfold aligned
  ipra_enter [hj] with [hi,hk] using [subst_lift,subst_fiber,subst_mul,subst_transpose,subst_row]
  ipra_scope j sh Δ shifting [X,B,m,i,k]
  have a := TerminalIndexedColumn.get (fiber_column X' B' m' k' j hk hj) hi
  have b := get (linearity X' B' m' j) hi hk
  exact a.eqTrans (b.eqTrans (transpose_dot _ (lift B' m') _ _ _ _ _ (across_row X' m' i' j hi hj) hi hj hk))

private theorem unit_match (X m i k : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] aligned (lift (fiber X (unit m) m k) m) (lift (row X m i) m) m i k := by
  unfold aligned
  ipra_enter [hj] with [hi,hk] using [subst_lift,subst_fiber,subst_row,subst_unit]
  ipra_scope j sh Δ shifting [X,m,i,k]
  have a := TerminalIndexedColumn.get (fiber_column X' (unit m') m' k' j hk hj) hi
  have h := across_row X' m' i' j hi hj
  ipra_specialize h at k' as v with [hk] using [across]
  exact a.eqTrans v

private theorem last_row (X m C i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] relation X (unit m) m C) :
    Γ ⊢[PRAAx] across (lift (walk X (unit m) m m) m)
      (mul (lift (row X m i) m) (lift (rows C m) m) m) m i zero := by
  unfold across
  ipra_enter [hk] with [hi,h] using [subst_relation,subst_row,subst_walk,subst_lift,subst_unit,subst_mul,subst_rows]
  ipra_scope k sh Δ shifting [X,m,C,i]
  ipra_specialize h at k as v with [hk] using [relation,subst_equal,subst_mul,subst_lift,subst_fiber,subst_walk,subst_rows]
  exact (TerminalIndexedColumn.get v hi).eqTrans (times _ _ (lift (rows C' m') m') _ _ _
    (unit_match X' m' i' k hi hk) hi hk)

theorem transfer (X B m C : PTm n) (h : Γ ⊢[PRAAx] relation X (unit m) m C) :
    Γ ⊢[PRAAx] relation X B m C := by
  unfold relation equal
  ipra_enter [hk,hi] with [h] using [subst_relation,subst_lift,subst_walk,subst_rows,subst_mul,subst_fiber,subst_unit]
  ipra_scope [k,i] sh Δ shifting [X,B,m,C]
  have hm := le_trans (Common.one_le_succ i) hi
  have a := get (linearity X' B' m' m') hi hk
  have b := transpose_dot _ (lift B' m') _ _ _ _ _ (last_row X' m' C' i hi h) hi hm hk
  have d := get (assoc (transpose (lift B' m') m' m') (lift (row X' m' i) m') (lift (rows C' m') m') m') hk hm
  have e := times _ _ (lift (rows C' m') m') _ _ _ (matched X' B' m' i k hi hk) hi hk
  exact (a.eqTrans b).eqTrans (e.eqTrans d).eqSymm

def unitRelations (p X Y Z m C D E : PTm n) :=
  monic p X (unit m) m C ⋏ monic p Y (unit m) m D ⋏ monic p Z (unit m) m E

theorem on_units (p X Y Z m C D E : PTm n) (h : Γ ⊢[PRAAx] unitRelations p X Y Z m C D E) :
    Γ ⊢[PRAAx] relations p X Y Z m C D E :=
  .andI h.andE₁ (.andI
    (.andI h.andE₂.andE₁.andE₁ (transfer Y (single p X m) m D h.andE₂.andE₁.andE₂))
    (.andI h.andE₂.andE₂.andE₁ (transfer Z (double p X Y m) m E h.andE₂.andE₂.andE₂)))

#print axioms transfer
#print axioms on_units

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
