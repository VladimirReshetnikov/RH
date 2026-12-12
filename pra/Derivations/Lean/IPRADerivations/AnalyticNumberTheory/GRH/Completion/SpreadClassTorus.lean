import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassSymmetry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassUnit

/-! Read the rational phase from the sum over nonzero scalars.
At a supported index the omitted zero scalar would contribute
one. The full scalar sum must be J at a zero of the additive
phase and zero at the remaining supported indices. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qzero qmul subst_qadd subst_qzero)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalMonicReconstruction (spike subst_spike spike_hit spike_miss)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qsub_congr)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalFubini (column subst_column)
open SpreadClassPairing (orbit average average_at)
open SpreadGramError (unitFraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem omit_zero (J u v X : PTm n) (hj : Γ ⊢[PRAAx] le two J)
    (h : Γ ⊢[PRAAx] qadd (naturalPoint one) X ≐ spike u (naturalPoint J) v) :
    Γ ⊢[PRAAx] qmul (weight one one (pred J)) X ≐ unitPhase J u v := by
  have hp := pred_pos hj
  have e : Γ ⊢[PRAAx] qmul (weight one one (pred J)) X ≐
      qmul (weight one one (pred J)) (qsub (spike u (naturalPoint J) v) (naturalPoint one)) := by
    refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (qsub_congr h (.eqRefl _)))
    ipra_gauss_eq
  refine e.eqTrans ?_
  ipra_cases (eq_or_ne v u) as [hit,miss] with [hj,hp]
  · refine (qmul_congr (.eqRefl _) (qsub_congr (spike_hit _ _ _ hit) (.eqRefl _))).eqTrans
      (Prf.eqTrans ?_ (unit_hit _ _ _ hj hit).eqSymm)
    have step := Common.pos_of_two_le hj
    unfold weight naturalPoint
    ipra_gauss_eq with [hp,step]
  · refine (qmul_congr (.eqRefl _) (qsub_congr (spike_miss _ _ _ miss) (.eqRefl _))).eqTrans
      (Prf.eqTrans ?_ (unit_miss _ _ _ miss).eqSymm)
    unfold weight naturalPoint unitFraction
    ipra_gauss_eq with [hp]

def torusSum (Y p r : PTm 2) (G J x y i : PTm n) :=
  column (orbit Y (pick (repack p) r)) i (pred J) (pairT (args G x y) y)

def readPhase (J u X V : PTm n) :=
  ((X ≐ qzero) ⋏ (V ≐ qzero)) ⋎
    ((qadd (naturalPoint one) X ≐ spike zero (naturalPoint J) u) ⋏ (V ≐ unitPhase J zero u))

ipra_subst torusSum
ipra_subst readPhase

theorem torus_sample (Y V p r t : PTm 2) (N G J x y : PTm n)
    (hj : Γ ⊢[PRAAx] le two J)
    (hr : Γ ⊢[PRAAx] selection r (pred J) G (args G x y) y)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      readPhase (Syn.shift J) (inst2 t (var 0) (Syn.shift y))
        (torusSum Y p r (Syn.shift G) (Syn.shift J) (Syn.shift x) (Syn.shift y) (var 0))
        (inst2 V (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] sample Y V p r N G (pred J) x y := by
  refine .andI (pred_pos hj) (.andI hr ?_)
  unfold matchesAt
  ipra_enter [hi] with [hj] using [subst_args]
  refine Prf.eqSymm ((average_at _ _ _ _ _).eqTrans ?_)
  have a := h.allOpen.wk.impE hi
  unfold readPhase at a
  ipra_cases a as [off,inside] with [hj]
  · exact (qmul_congr (.eqRefl _) off.andE₁).eqTrans ((qmul_zero_right _).eqTrans off.andE₂.eqSymm)
  · exact (omit_zero _ _ _ _ hj inside.andE₁).eqTrans inside.andE₂.eqSymm

#print axioms torus_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
