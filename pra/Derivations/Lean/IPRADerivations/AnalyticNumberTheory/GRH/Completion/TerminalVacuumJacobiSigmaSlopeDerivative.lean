import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeSubst

/-! The literal iPRA derivative statement at any signed lattice
point. For each precision choose the radius before quantifying over
all grid denominators and displacements. Only the start of the
observation tail may depend on the displacement. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode subst_decode)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open TerminalVacuumJacobiSigmaChartModulus (allowed subst_allowed)
open TerminalVacuumJacobiSigmaSlopeLimit (radius clock quotient_limit)
open TerminalVacuumJacobiSigmaSlopeQuotient (shifted)
open TerminalVacuumJacobiSigmaSlopeSubst (subst_value subst_shifted subst_radius subst_clock)
open TerminalVacuumJacobiSigmaSlopeValue (valueF value)
open TerminalVacuumJacobiSigmaUnweightedRatio (quotientF)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def estimate (d H u v t x j : PTm n) :=
  let a := decode (fstT (sndT x))
  let b := decode (sndT (sndT x))
  distanceBounded (ap2 quotientF j (shifted (fstT x) d H a b (decode u) (decode v)))
    (ap2 valueF j (value d (decode u) (decode v))) one (unit t)

local notation "sh" => Syn.shift

def tail (d H u v t x p : PTm n) : Fm PTm n :=
  .all (le (sh p) (var 0) ⟶ estimate (sh d) (sh H) (sh u) (sh v) (sh t) (sh x) (var 0))

def limit (d H u v t x : PTm n) : Fm PTm n :=
  .ex (tail (sh d) (sh H) (sh u) (sh v) (sh t) (sh x) (var 0))

def ball (d H u v t r : PTm n) : Fm PTm n :=
  .all (allowed (sh r) (var 0) ⟶ limit (sh d) (sh H) (sh u) (sh v) (sh t) (var 0))

def accuracy (d H u v t : PTm n) : Fm PTm n :=
  .ex (ball (sh d) (sh H) (sh u) (sh v) (sh t) (var 0))

def derivative (d H u v : PTm n) : Fm PTm n :=
  .all (accuracy (sh d) (sh H) (sh u) (sh v) (var 0))

ipra_subst estimate [subst_decode,subst_distanceBounded]
ipra_subst tail [Syn.subst_shift,Syn.shift_subst]
ipra_subst limit [Syn.subst_shift,Syn.shift_subst]
ipra_subst ball [Syn.subst_shift,Syn.shift_subst]
ipra_subst accuracy [Syn.subst_shift,Syn.shift_subst]
ipra_subst derivative [Syn.subst_shift,Syn.shift_subst]

private theorem late (d H u v t x : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (h : Γ ⊢[PRAAx] allowed (radius d H t (decode u) (decode v)) x) :
    Γ ⊢[PRAAx] limit d H u v t x := by
  let p := clock (fstT x) d H t (decode (fstT (sndT x))) (decode (sndT (sndT x))) (decode u) (decode v)
  refine .exI p ?_
  simp only [subst_tail,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  unfold tail p
  ipra_enter [hj] with [hd,hH,h] using [subst_clock,subst_decode,subst_estimate,subst_allowed,subst_radius]
  ipra_scope j lift Δ shifting [d,H,u,v,t,x]
  exact quotient_limit (fstT x') d' H' t' j _ _ (decode u') (decode v') h.andE₁ hd hH h.andE₂.andE₁ h.andE₂.andE₂ hj

theorem at_radius (d H u v t : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] ball d H u v t (radius d H t (decode u) (decode v)) := by
  unfold ball
  ipra_enter [h] with [hd,hH] using [subst_decode,subst_radius,subst_allowed,subst_limit]
  exact late _ _ _ _ _ _ hd hH h

theorem at_precision (d H u v t : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] accuracy d H u v t := by
  refine .exI (radius d H t (decode u) (decode v)) ?_
  simpa only [subst_ball,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using at_radius d H u v t hd hH

theorem lattice_derivative (d H u v : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] derivative d H u v := by
  unfold derivative
  ipra_enter with [hd,hH] using [subst_accuracy]
  exact at_precision _ _ _ _ _ hd hH

#print axioms at_radius
#print axioms at_precision
#print axioms lattice_derivative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeDerivative
