import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianUnitaryGain

/-! # Changing only the initial space of a matrix chain

An isometry into the first space may be applied on the right of
the first transition. All subsequent matrices and all the output
dimensions are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra (matId)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (gram subst_gram)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open RationalArithmetic (select select_one select_zero subst_select)

variable {n : ℕ} {Γ : List (Fm PTm n)} {j o e A U m s R : PTm n} {dim : PTm 2}

def firstStep (j A U m b s : PTm n) :=
  select (sg j) (rightMap A U m b s) A

ipra_subst firstStep [sg]

theorem first_gain (iso : Γ ⊢[PRAAx] gram U (inst2 dim zero o) s ≐ matId s)
    (gain : Γ ⊢[PRAAx] squaredGain A m (inst2 dim j o) R) :
    Γ ⊢[PRAAx] squaredGain (firstStep j A U m (inst2 dim j o) s) m
      (select (sg j) s (inst2 dim j o)) R := by
  unfold firstStep
  ipra_cases (eq_or_ne j zero) as [start,later] with [iso,gain]
  · have h : _ ⊢[PRAAx] sg j ≐ zero :=
      (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) start)).eqTrans sg_zero
    ipra_rw [select_zero _ _ _ h,select_zero _ _ _ h] using [subst_squaredGain]
    ipra_rw [← congrInst2 dim start (.eqRefl o)] at iso using [subst_gram]
    exact squaredGain_right_isometry iso gain
  · have h := Common.sg_of_one_le (OrderTactics.one_le_of_ne_zero later)
    ipra_rw [select_one _ _ _ h,select_one _ _ _ h] using [subst_squaredGain]
    exact gain

def initialDim (dim size : PTm 2) : PTm 2 := select (sg (var 0)) size dim

def initialStep (dim size step map : PTm 2) : PTm 2 :=
  let j := fstT (var 0)
  let x : PTm 2 := var 1
  firstStep j step map (inst2 dim (succ j) x) (inst2 dim j x) (inst2 size j x)

theorem initial_dim_at (dim size : PTm 2) (j o : PTm n) :
    inst2 (initialDim dim size) j o = select (sg j) (inst2 size j o) (inst2 dim j o) := by
  simp only [inst2,initialDim,subst_select,sg,Syn.subst_var,Matrix.cons_val_zero,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero]

theorem initial_step_at (dim size step map : PTm 2) (o : PTm n) (hj : Γ ⊢[PRAAx] fstT e ≐ j) :
    Γ ⊢[PRAAx] inst2 (initialStep dim size step map) e o ≐
      firstStep j (inst2 step e o) (inst2 map e o) (inst2 dim (succ j) o)
        (inst2 dim j o) (inst2 size j o) := by
  rw [initialStep,inst2,subst_firstStep]
  simp only [subst_inst2,subst_fstT,PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [hj] using [subst_firstStep,subst_inst2]

theorem initial_gain {size step map : PTm 2} (hj : Γ ⊢[PRAAx] fstT e ≐ j)
    (iso : Γ ⊢[PRAAx] gram (inst2 map e o) (inst2 dim zero o) (inst2 size j o) ≐ matId (inst2 size j o))
    (gain : Γ ⊢[PRAAx] squaredGain (inst2 step e o) (inst2 dim (succ j) o) (inst2 dim j o) R) :
    Γ ⊢[PRAAx] squaredGain (inst2 (initialStep dim size step map) e o)
      (inst2 (initialDim dim size) (succ j) o) (inst2 (initialDim dim size) j o) R := by
  rw [initial_dim_at,initial_dim_at]
  ipra_rw [initial_step_at dim size step map o hj,select_one _ _ _ (sg_succ j)] using [subst_squaredGain]
  exact first_gain iso gain

#print axioms subst_firstStep
#print axioms first_gain
#print axioms initial_dim_at
#print axioms initial_step_at
#print axioms initial_gain

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
