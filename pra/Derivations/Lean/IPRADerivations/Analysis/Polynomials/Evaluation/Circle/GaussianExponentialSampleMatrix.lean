import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianExponentialCommonGrid
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianRotationProfiles
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianExponentialFamily

/-! # A matrix of translated exponential sums

The outer coordinate chooses the rotation and the inner coordinate
chooses a coefficient family. The constant weight at a row can be
read from either a tagged sample or the code for the whole grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianBalancedRadiusSyntax (unit subst_unit)
open GaussianExponentialPolynomialSum (values subst_values config subst_config tableData subst_tableData)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (subst_distanceBounded)
open GaussianRationalRelativeNormAlgebra (fixedKernel fixedAt rotationBody rotationBody_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gridData (m r K N x k l : PTm n) :=
  pairT x (tableData m r K N (circleRows k l))

ipra_subst gridData [subst_pairT,subst_tableData,subst_circleRows]

def tag : PTm 2 := pairT (var 0) (var 1)

def stable (u : PTm 2) : PTm 2 := inst2 u (var 0) (fstT (sndT (var 1)))

def sample (f : PTm 2) : PTm 2 :=
  let j := fstT (var 1)
  let s := sndT (var 1)
  let q := fstT (sndT s)
  let d := sndT (sndT s)
  let y := config (fstT q) (sndT q) (fstT s)
  point (values f (fstT (fstT d)) (sndT (fstT d)) (pairT (var 0) y) (entry (sndT d) j))

theorem tag_at (j s : PTm n) : inst2 tag j s = pairT j s := by simp [tag,inst2]

theorem stable_at (u : PTm 2) (i j x v : PTm n) :
    Γ ⊢[PRAAx] inst2 (stable u) i (pairT j (pairT x v)) ≐ inst2 u i x := by
  ipra_eval! [stable,subst_inst2]

theorem stable_fixed (u : PTm 2) (L M x v : PTm n) :
    Γ ⊢[PRAAx] fixedKernel (stable u) (stable u) tag L M (pairT x v) := by
  unfold fixedKernel fixedAt
  ipra_enter [_hi,_hj] using [subst_inst2,subst_pairT]
  rw [tag_at]
  exact (stable_at u _ _ _ _).eqTrans (stable_at u _ _ _ _).eqSymm

theorem sample_at (f : PTm 2) (m r K N x k l i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (sample f) i (inst2 tag j (gridData m r K N x k l)) ≐
      point (values f K N (pairT i (config m r x)) (entry (circleRows k l) j)) := by
  rw [tag_at]
  ipra_eval! [sample,gridData,tableData,subst_values,subst_point,subst_config,subst_pairT,subst_entry]

theorem sample_observations (f : PTm 2) (m r K N x k l i Q : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] observations f (rotationBody (sample f) tag) K N (pairT i (config m r x))
      k l (pairT i (gridData m r K N x k l)) zero Q := by
  unfold observations
  ipra_enter [_hj] with [hq] using [subst_pairT,subst_gridData,subst_unit,PTm.subst_succ,
    subst_distanceBounded,subst_point,subst_values,subst_config,subst_entry,subst_circleRows,subst_inst2]
  ipra_scope j sh Δ
  have e := (rotationBody_at (Γ := Δ) (sample f) tag j (sh i)
    (gridData (sh m) (sh r) (sh K) (sh N) (sh x) (sh k) (sh l))).eqTrans
    (sample_at f _ _ _ _ _ _ _ _ _)
  exact distance_congr (.eqRefl _) e.eqSymm (.eqRefl _) (.eqRefl _) (MetricTactics.distance_refl hq)

#print axioms tag_at
#print axioms stable_at
#print axioms stable_fixed
#print axioms sample_at
#print axioms sample_observations

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
