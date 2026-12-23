import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianResidueDot
import IPRADerivations.Algebra.FiniteSeries.ColumnPowerProduct

/-! # Matrix action on evaluation at a power sequence

Read integral columns by natural representatives modulo q. If the power
sum of each column of A is the corresponding power times X, evaluating
a column of AB amounts to multiplying the reading of that column of B by X.
Both the rectangular dimensions and the choice of representatives are free. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.GaussianResidueDot

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborIntegralResidue (holds subst_holds)
open SpreadNeighborScalar (residue subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {q F R S W A B X m k N j x y z : PTm n} {f g r : PTm 2}

def readsColumn (f : PTm 2) (q m A j x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    holds (cell (Syn.shift A) (var 0) (Syn.shift j)) (Syn.shift q)
      (inst2 f (var 0) (Syn.shift x)))

ipra_subst readsColumn [Syn.shift_subst,Syn.subst_shift,subst_holds,subst_cell,subst_inst2]

theorem reads_at {i : PTm n} (h : Γ ⊢[PRAAx] readsColumn f q m A j x)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] holds (cell A i j) q (inst2 f i x) := by
  ipra_elim h at i with [hi] using [readsColumn,subst_holds,subst_cell,subst_inst2]

variable [Coefficients]

def powerAction (f : PTm 2) (q F R S W m k A x X : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    readsColumn f (Syn.shift q) (Syn.shift m) (Syn.shift A) (var 0)
      (pairT (var 0) (Syn.shift x)) ⋏
    (scalarPowerSum f (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (Syn.shift W) (Syn.shift m) (pairT (var 0) (Syn.shift x)) ≐
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X)
        (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift W) (var 0))))

omit [Coefficients] in
ipra_subst powerAction [Syn.shift_subst,Syn.subst_shift,subst_readsColumn,subst_pairT,
  subst_scalarPowerSum,subst_coeffMul,subst_coeffPower]

theorem action_column_read (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j N)
    (act : Γ ⊢[PRAAx] powerAction f q F R S W m k A x X)
    (rhs : Γ ⊢[PRAAx] readsColumn r q k B j y) :
    Γ ⊢[PRAAx] readsColumn (columnSum f r) q m (rightMap A B m k N) j
      (pairT k (pairT x y)) := by
  unfold readsColumn
  ipra_enter [hi] with [act,rhs,hq,hj] using
    [subst_powerAction,subst_readsColumn,subst_rightMap,subst_pairT]
  ipra_rw [right_map_cell _ _ _ _ _ _ _ hi hj] using [subst_holds]
  refine holds_column_sum f r _ _ _ _ _ _ _ _ _ hq ?_ rhs
  ipra_enter [hb] with [hi]
  have col := act.allOpen
  simp only [List.map_cons,List.map_map,Fm.shift,subst_lt,Syn.shift,Syn.subst_var] at col
  exact reads_at (col.wk.impE hb).andE₁ hi

variable [ModularCoefficients]

theorem reads_column_value (F R S W : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (lhs : Γ ⊢[PRAAx] readsColumn f q m A j x)
    (rhs : Γ ⊢[PRAAx] readsColumn g q m A j z) :
    Γ ⊢[PRAAx] scalarPowerSum f q F R S W m x ≐ scalarPowerSum g q F R S W m z := by
  refine scalar_power_sum_congr _ _ _ _ hq ?_
  ipra_enter [hi]
  exact holds_rem_eq (lhs.allOpen.wk.impE hi) (rhs.allOpen.wk.impE hi)

theorem apply_power_action (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hj : Γ ⊢[PRAAx] lt j N) (act : Γ ⊢[PRAAx] powerAction f q F R S W m k A x X)
    (rhs : Γ ⊢[PRAAx] readsColumn r q k B j y)
    (out : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 g (var 0) (Syn.shift z) ≐ residue (cell (Syn.shift (rightMap A B m k N))
        (var 0) (Syn.shift j)) (Syn.shift q))) :
    Γ ⊢[PRAAx] scalarPowerSum g q F R S W m z ≐
      coeffMul q F R S X (scalarPowerSum r q F R S W k y) := by
  have reading := action_column_read hq hj act rhs
  refine (reads_column_value F R S W hq (f := g) (x := z) ?_ reading).eqTrans ?_
  · exact .allImpI (.andI reading.allImpOpen.andE₁ (rem_of_eq out.allImpOpen.eqSymm))
  refine column_power_product (u := scalarPowerBody r) (z := productData q F R S W y) r y hq ?_
  ipra_enter [hb] with [hq,hF] using [subst_productData]
  exact scalar_power_product_term hq hF (.eqRefl _) (act.allOpen.wk.impE hb).andE₂

#print axioms reads_at
#print axioms action_column_read
#print axioms reads_column_value
#print axioms apply_power_action

end LeanProofs.IPRA.Analysis.GaussianResidueDot
