import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFixedTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianInitialRestriction

/-! # Fixed spaces when a chain starts with a rectangular injection

Only the first step needs the injection. Its columns are fixed by
the original source projection, so the reduced source can use the
identity projection. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFixedColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open GaussianMatrixEnergy (firstStep initialStep initialDim initial_step_at initial_dim_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open RationalArithmetic (select_one select_zero)
open SpreadCodedMatrixAlgebra (matId subst_matId)
open SpreadMatrixTrace (same subst_same chain flip assoc post)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U P k s e j o : PTm n}
    {dim proj size step map : PTm 2}

theorem carries_congr {A Y Q R S u v m : PTm n}
    (a : Γ ⊢[PRAAx] A ≐ Y) (p : Γ ⊢[PRAAx] P ≐ R) (q : Γ ⊢[PRAAx] Q ≐ S)
    (b : Γ ⊢[PRAAx] k ≐ u) (d : Γ ⊢[PRAAx] m ≐ v)
    (h : Γ ⊢[PRAAx] carries Y R S u v) :
    Γ ⊢[PRAAx] carries A P Q k m := by
  ipra_rw [a,p,q,b,d] using [subst_carries]
  exact h

theorem fixed_congr {Q V b t : PTm n} (p : Γ ⊢[PRAAx] P ≐ Q) (a : Γ ⊢[PRAAx] U ≐ V)
    (d : Γ ⊢[PRAAx] k ≐ b) (w : Γ ⊢[PRAAx] s ≐ t)
    (h : Γ ⊢[PRAAx] same (rightMap Q V b b t) V b t) :
    Γ ⊢[PRAAx] same (rightMap P U k k s) U k s := by
  ipra_rw [p,a,d,w] using [subst_same,subst_rightMap]
  exact h

theorem carries_input (R : PTm n) (h : Γ ⊢[PRAAx] same (rightMap P U k k s) U k s) :
    Γ ⊢[PRAAx] carries U R P k s :=
  chain (flip (assoc P U R k k s s)) (post R s h)

theorem initial_carries (index : Γ ⊢[PRAAx] fstT e ≐ j)
    (seed : let k := inst2 dim zero o
      let v := inst2 map e o
      let s := inst2 size j o
      Γ ⊢[PRAAx] same (rightMap (inst2 proj zero o) v k k s) v k s)
    (a : Γ ⊢[PRAAx] carries (inst2 step e o) (inst2 proj j o) (inst2 proj (succ j) o)
      (inst2 dim (succ j) o) (inst2 dim j o)) :
    let p := initialDim proj (matId size)
    let d := initialDim dim size
    Γ ⊢[PRAAx] carries (inst2 (initialStep dim size step map) e o)
      (inst2 p j o) (inst2 p (succ j) o) (inst2 d (succ j) o) (inst2 d j o) := by
  dsimp only
  rw [initial_dim_at,initial_dim_at,initial_dim_at,initial_dim_at]
  have id : inst2 (matId size) j o = matId (inst2 size j o) := by rw [inst2,subst_matId]; rfl
  rw [id]
  ipra_rw [initial_step_at dim size step map o index,select_one _ _ _ (sg_succ j),
    select_one _ _ _ (sg_succ j)] using [subst_carries]
  unfold firstStep
  ipra_cases (eq_or_ne j zero) as [start,later] with [seed,a]
  · have h : _ ⊢[PRAAx] sg j ≐ zero :=
      (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) start)).eqTrans sg_zero
    ipra_rw [select_zero _ _ _ h,select_zero _ _ _ h,select_zero _ _ _ h] using [subst_carries]
    ipra_rw [← congrInst2 dim start (.eqRefl o),← congrInst2 proj start (.eqRefl o)] at seed
      using [subst_same,subst_rightMap]
    exact carries_comp a (carries_input _ seed)
  · have h := Common.sg_of_one_le (OrderTactics.one_le_of_ne_zero later)
    ipra_rw [select_one _ _ _ h,select_one _ _ _ h,select_one _ _ _ h] using [subst_carries]
    exact a

#print axioms carries_congr
#print axioms fixed_congr
#print axioms carries_input
#print axioms initial_carries

end LeanProofs.IPRA.Analysis.GaussianFixedColumns
