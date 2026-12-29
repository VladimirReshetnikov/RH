import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTraces

/-! # Testing polynomial values by weighted power traces

After each Horner step, pair the partial polynomial with the
remaining power followed by a fixed weight. Cyclicity is not
needed and the weight need not commute with either matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1520000
set_option maxRecDepth 26700

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalAlgebra (add_congr multiply_congr)
open RationalArithmetic (add multiply)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq subst_matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B W m d k j : PTm n}

def weightedPowers (A B W m d : PTm n) :=
  let r := Syn.shift m
  let t := fun X => matTrace (matMul (power (Syn.shift X) r (var 0)) (Syn.shift W) r r r) r
  Fm.all (lt (var 0) (Syn.shift d) ⟶ t A ≐ t B)

ipra_subst weightedPowers [Syn.shift_subst,Syn.subst_shift,subst_matTrace,subst_matMul,subst_power]

theorem weightedPowers.atIndex (w : Γ ⊢[PRAAx] weightedPowers A B W m d)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] matTrace (matMul (power A m j) W m m m) m ≐
      matTrace (matMul (power B m j) W m m m) m := by
  ipra_elim w at j with [hj] using [weightedPowers,subst_matTrace,subst_matMul,subst_power]

private theorem advance (F : PTm 2) (A W m y j : PTm n) (hk : Γ ⊢[PRAAx] le k d) :
    let t := fun i l => matTrace
      (matMul (scalarHorner F A m d y i) (matMul (power A m l) W m m m) m m m) m
    Γ ⊢[PRAAx] t (succ k) j ≐ add (t k (succ j))
      (multiply (matTrace (matMul (power A m j) W m m m) m) (inst2 F k y)) := by
  have next := matEq_trans (matMul_congr_left W m m m
    (matEq_of_eq (power_succ (Γ := Γ) A m j))) (matMul_assoc _ _ _ m m m m)
  exact (trace_scalarHorner_succ F A (matMul (power A m j) W m m m) m y hk).eqTrans
    (add_congr (matTrace_congr_matEq (matMul_congr_right _ m m m (matEq_symm next))) (.eqRefl _))

private theorem prefix_weighted (F : PTm 2) (y : PTm n)
    (w : Γ ⊢[PRAAx] weightedPowers A B W m (succ d)) (hk : Γ ⊢[PRAAx] le k (succ d)) :
    let t := fun X => matTrace (matMul (scalarHorner F X m d y k)
      (matMul (power X m (monus (succ d) k)) W m m m) m m m) m
    Γ ⊢[PRAAx] t A ≐ t B := by
  dsimp only
  ipra_induct_upto k (trivial) using [subst_matTrace,subst_matMul,subst_scalarHorner,subst_power]
  · have z (X Y : PTm n) := (matTrace_congr_matEq (matMul_congr_left Y m m m
      (scalarHorner_zero (Γ := Γ) F X m d y))).eqTrans (trace_zero Y m)
    exact (z A _).eqTrans (z B _).eqSymm
  ipra_step [ih,hi] with [w,hk] using
    [subst_matTrace,subst_matMul,subst_scalarHorner,subst_power,subst_weightedPowers]
  ipra_scope i sh Δ shifting [A,B,W,m,d,y]
  have lt := lt_of_lt_of_le hi hk
  have e := weightedPowers.atIndex w (Common.monus_succ_lt _ _ lt)
  let j := monus (succ d') (succ i)
  ipra_rw [Common.monus_succ_of_lt lt] at ih using [subst_matTrace,subst_matMul,subst_power]
  exact ipra_chain [advance F A' W' m' y' j (Common.le_of_lt_succ lt),
    add_congr ih (multiply_congr e (.eqRefl _)),
    ← advance F B' W' m' y' j (Common.le_of_lt_succ lt)]

theorem weightedPowers.horner (F : PTm 2) (y : PTm n)
    (w : Γ ⊢[PRAAx] weightedPowers A B W m (succ d)) :
    Γ ⊢[PRAAx] matTrace (matMul (scalarHorner F A m d y (succ d)) W m m m) m ≐
      matTrace (matMul (scalarHorner F B m d y (succ d)) W m m m) m := by
  have e := prefix_weighted F y w (le_refl (succ d))
  dsimp only at e
  ipra_rw [monus_self (succ d),power_zero A m,power_zero B m] at e using [subst_matTrace,subst_matMul]
  have drop (X : PTm n) := matTrace_congr_matEq
    (matMul_congr_right X m m m (matMul_id_left (Γ := Γ) W m m))
  exact (drop _).eqSymm.eqTrans (e.eqTrans (drop _))

#print axioms weightedPowers.atIndex
#print axioms weightedPowers.horner

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
