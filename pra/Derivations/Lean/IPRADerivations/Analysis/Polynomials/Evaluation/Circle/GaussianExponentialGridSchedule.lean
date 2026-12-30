import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianExponentialSampleCenters

/-! # Sampling all rows at the computed order

Choose the grid using the initial order alone. Adding t exponential
terms changes just the sampled values, so the other data can be
chosen once for all truncations. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open GaussianBalancedRadiusSyntax (unit subst_unit)
open GaussianExponentialPolynomialSum (config subst_config commonOrder subst_commonOrder
  family family_shape family_centered family_factored point_central_product)
open GaussianFiniteSumSquaredNorm (timesCount)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRelativeNormAlgebra (rotationTotal rotationTotal_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength subst_binaryLength)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i M Q : PTm n}

def initialOrder (f : PTm 2) (m r N M x Q : PTm n) :=
  commonOrder f N M (config m r x) Q

def gridHeight (f : PTm 2) (m r N M x Q : PTm n) :=
  binaryLength (degree m r (initialOrder f m r N M x Q))

def gridSize (f : PTm 2) (m r N M x Q : PTm n) :=
  unit (succ (gridHeight f m r N M x Q))

def fine (f : PTm 2) (m r N M x Q : PTm n) :=
  gridPrecision f m r (initialOrder f m r N M x Q) N M (config m r x) Q

def input (f : PTm 2) (m r N M x Q t : PTm n) :=
  gridData m r (initialOrder f m r N M x Q+t) N x
    (gridHeight f m r N M x Q) (fine f m r N M x Q)

ipra_subst initialOrder [subst_commonOrder,subst_config]
ipra_subst gridHeight [subst_binaryLength,subst_degree,subst_initialOrder]
ipra_subst gridSize [subst_unit,PTm.subst_succ,subst_gridHeight]
ipra_subst fine [subst_gridPrecision,subst_initialOrder,subst_config]
ipra_subst input [subst_gridData,subst_initialOrder,PTm.subst_add,subst_gridHeight,subst_fine]

theorem sample_total_error (a b C D : PTm 2) (m r N x t : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hi : Γ ⊢[PRAAx] lt i M) :
    let f := family a b C D
    let L := gridSize f m r N M x Q
    let s := input f m r N M x Q t
    Γ ⊢[PRAAx] distanceBounded
      (timesCount L (inst2 (centers a b) i (pairT L s)))
      (inst2 (rotationTotal (sample f) tag) i (pairT L s)) (L*(num 3*one)) Q := by
  intro f L s
  let K := initialOrder f m r N M x Q
  let k := gridHeight f m r N M x Q
  let l := fine f m r N M x Q
  have obs := sample_observations f m r (K+t) N x k l i Q hq
  have avg := row_total t hq hi (family_shape a b C D m r N i x)
    (family_centered a b C D m r N i x) obs
  have origin := (point_central_product (family_factored (Γ := Γ) a b C D m r N i x)).eqTrans
    (centers_at a b m r (K+t) N x k l i L).eqSymm
  exact distance_congr (qmul_congr (.eqRefl _) origin)
    (rotationTotal_at (sample f) tag i L s).eqSymm (.eqRefl _) (.eqRefl _) avg

#print axioms sample_total_error

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
