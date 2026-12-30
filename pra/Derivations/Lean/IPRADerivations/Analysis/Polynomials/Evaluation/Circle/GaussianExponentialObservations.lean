import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianCircleObservations
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianExponentialPolynomialCenter
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianExponentialPolynomialTail

/-! # Polynomial observations from a sum of exponential terms

Only the observed values need to fit a sufficiently late exponential
sum. The polynomial tested on the grid uses the earlier, computed
cutoff. Its center agrees exactly with the sum of the amplitudes. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianBalancedRadiusSyntax (unit subst_unit)
open GaussianExponentialPolynomialSum (shape subst_shape centered central cost subst_cost order subst_order
  table subst_table table_length table_evaluation values subst_values values_center cutoff_distance)
open GaussianRationalConjugation (point point_congr point_distance subst_point)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same
  distance_radius_mono_same)
open GaussianRationalHorner (evaluate subst_evaluate qzero)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f F : PTm 2}
  {m r N x z k l y t w A Q H B : PTm n}

def observations (f F : PTm 2) (K N x k l y A Q : PTm n) :=
  Fm.all (lt (var 0) (unit (succ (Syn.shift k))) ⟶
    distanceBounded (point (values f (Syn.shift K) (Syn.shift N) (Syn.shift x)
      (entry (circleRows (Syn.shift k) (Syn.shift l)) (var 0))))
      (inst2 F (var 0) (Syn.shift y)) (Syn.shift A) (Syn.shift Q))

ipra_subst observations [Syn.shift_subst,Syn.subst_shift,subst_unit,PTm.subst_succ,
  subst_distanceBounded,subst_point,subst_values,subst_entry,subst_circleRows,subst_inst2]

theorem exponential_sample (t : PTm n) (hq : Γ ⊢[PRAAx] le one Q)
    (ha : Γ ⊢[PRAAx] le (cost (fstT f) N x) H) (hb : Γ ⊢[PRAAx] le (cost (sndT f) N x) B)
    (h : Γ ⊢[PRAAx] shape f m r N x) (hz : Γ ⊢[PRAAx] bounded z one one) :
    let K := order N H B Q
    Γ ⊢[PRAAx] distanceBounded (point (evaluate (table f m r K N x) z))
      (point (values f (K+t) N x z)) one Q := by
  intro K
  have e := distance_symmetric _ _ _ _ hq (cutoff_distance Q t ha hb hq hz)
  exact distance_congr (point_congr (table_evaluation f m r K N x z h)).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (point_distance _ _ _ _ hq e)

theorem exponential_observations (hq : Γ ⊢[PRAAx] le one Q)
    (ha : Γ ⊢[PRAAx] le (cost (fstT f) N x) H) (hb : Γ ⊢[PRAAx] le (cost (sndT f) N x) B)
    (h : Γ ⊢[PRAAx] shape f m r N x) (h₀ : Γ ⊢[PRAAx] centered f N x)
    (hw : Γ ⊢[PRAAx] distanceBounded w (point (central f N x)) A Q)
    (hf : Γ ⊢[PRAAx] observations f F (order N H B Q+t) N x k l y A Q) :
    let K := order N H B Q
    Γ ⊢[PRAAx] circleApprox F (table f m r K N x) (m+K*r) k l y w (succ A) Q := by
  intro K
  refine .andI (table_length f m r K N x) (.andI ?_ ?_)
  · have e := (table_evaluation f m r K N x qzero h).eqTrans (values_center f K N x h₀)
    exact distance_congr (.eqRefl _) (point_congr e).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hq (le_succ_self A) hw)
  unfold K
  ipra_enter [hi] with [hq,h,ha,hb] using [subst_cost,subst_shape,subst_order,subst_table,subst_distanceBounded,
    subst_point,subst_evaluate,subst_entry,subst_circleRows,subst_inst2,PTm.subst_succ,subst_unit]
  have approx := exponential_sample (Syn.shift t) hq ha hb h (circle_row_bound (Syn.shift l) hi)
  have fit := hf.allOpen.wk.impE hi
  simp only [Syn.shift,PTm.subst_add,subst_order] at fit
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hq approx fit)

#print axioms exponential_sample
#print axioms exponential_observations

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
