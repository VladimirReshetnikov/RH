import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedLattice
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRoundedFactor
import IPRADerivations.Foundations.DemandRecursion

/-! # Project a rational lattice and a target column down to rank zero

A state stores the form and the target at the current rank. The backward
demand schedule computes each state from the next higher one. The same
integer clears the inverse of every form in the schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalCovering

open_ipra
open LeanProofs.IPRA.Foundations.BackwardDemand
open RationalGaugeMinimum (shortVector subst_shortVector short_vector)
open RationalIntegralProjection (rank subst_rank)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalMatrixTraceAndProjectors (metricComplementProjector subst_metricComplementProjector)
open RationalProjectionDual (rows subst_rows reduced subst_reduced metric subst_metric remove_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G m C t N K : PTm n}

def projection (G m : PTm n) :=
  metricComplementProjector G (shortVector G m) m one

def descend (m K : PTm n) :=
  let G := fstT K
  let P := projection G m
  pairT (reduced G P m) (matMul (rows P m) (sndT K) (rank P m m) m one)

ipra_subst projection [subst_metricComplementProjector,subst_shortVector]
ipra_subst descend [subst_projection,subst_reduced,subst_matMul,subst_rank,subst_rows]

theorem dimension (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] le one C)
    (g : Γ ⊢[PRAAx] metric G m C) :
    let P := projection G m
    Γ ⊢[PRAAx] rank P m m + one ≐ m ⋏ metric (reduced G P m) (rank P m m) C :=
  remove_one g (short_vector hm hc g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂).andE₂.andE₁

theorem descend_metric (hc : Γ ⊢[PRAAx] le one C)
    (g : Γ ⊢[PRAAx] metric (fstT K) (succ t) C) :
    Γ ⊢[PRAAx] metric (fstT (descend (succ t) K)) t C := by
  have h := dimension (Common.one_le_succ t) hc g
  have q := succ_inj ((succ_eq_add_one _).eqTrans h.andE₁)
  have small := h.andE₂
  ipra_rw [q] at small using [subst_metric]
  unfold descend
  ipra_rw [fst_pair] using [subst_metric]
  exact small

def demand : PR 3 := PTm.toPR (descend (succ (var 0)) (var 1) : PTm 3)

theorem demand_at (t K x : PTm n) : Γ ⊢[PRAAx] ap3 demand t K x ≐ descend (succ t) K := by
  simpa only [ap3,demand,subst_descend,PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one] using
    (toPR_eq (Γ := Γ) (descend (succ (var 0)) (var 1) : PTm 3) ![t,K,x])

def state (N K t : PTm n) := horizon demand N K t zero

ipra_subst state [subst_horizon]

theorem final_state (N K : PTm n) : Γ ⊢[PRAAx] state N K N ≐ K :=
  horizon_final demand N K zero

theorem state_step (K : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] state N K t ≐ descend (succ t) (state N K (succ t)) :=
  (horizon_step demand N K t zero ht).eqTrans (demand_at _ _ _)

theorem backward_metric (j : PTm n) (hc : Γ ⊢[PRAAx] le one C)
    (g : Γ ⊢[PRAAx] metric (fstT K) N C) :
    Γ ⊢[PRAAx] le j N ⟶ metric (fstT (backward demand N K j zero)) (monus N j) C := by
  ipra_binduct j using [subst_backward,subst_metric]
  · ipra_rw [backward_zero,monus_zero] using [subst_metric]
    exact .impI g.wk
  · ipra_step [ih] with [hc] using [subst_backward,subst_metric]
    ipra_enter [hi] with [ih,hc]
    have cur := ih.impE (le_trans (le_succ_self _) hi)
    ipra_rw [Common.monus_succ_of_lt hi] at cur using [subst_metric]
    ipra_rw [backward_succ,demand_at] using [subst_metric]
    exact descend_metric hc cur

theorem state_metric (hc : Γ ⊢[PRAAx] le one C)
    (g : Γ ⊢[PRAAx] metric (fstT K) N C) (ht : Γ ⊢[PRAAx] le t N) :
    Γ ⊢[PRAAx] metric (fstT (state N K t)) t C := by
  have cur := (backward_metric (monus N t) hc g).impE (Common.monus_le_self _ _)
  ipra_rw [Common.monus_monus_of_le ht] at cur using [subst_metric]
  exact cur

#print axioms dimension
#print axioms descend_metric
#print axioms state_step
#print axioms state_metric

end LeanProofs.IPRA.Analysis.RationalCovering
