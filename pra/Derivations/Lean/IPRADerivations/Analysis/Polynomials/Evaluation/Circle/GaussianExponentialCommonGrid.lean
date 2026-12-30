import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianExponentialCircularMean
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianExponentialFamilyBounds

/-! # One rotation grid for a finite family of exponential sums

The input to row i is (i,x). Its approximating polynomial is computed
at the common order. All rows and all later exponential orders use
the same sample count and precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open GaussianBalancedRadiusSyntax (unit)
open GaussianExponentialPolynomialSum (shape centered central commonOrder subst_commonOrder
  cost_le_largest table tables tables_at tableData subst_tableData)
open GaussianFiniteSumSquaredNorm (timesCount)
open GaussianRationalConjugation (point)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength subst_binaryLength)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f F : PTm 2} {N M m r i x y Q : PTm n}

def degree (m r K : PTm n) := m+K*r

def gridPrecision (f : PTm 2) (m r K N M x Q : PTm n) :=
  let d := degree m r K
  sharedPrecision (tables f) M (tableData m r K N x) d (binaryLength d) Q

ipra_subst degree
ipra_subst gridPrecision [subst_sharedPrecision,subst_tableData,subst_degree,subst_binaryLength]

theorem table_loss (f : PTm 2) (m r K N x d k Q : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    let l := sharedPrecision (tables f) M (tableData m r K N x) d k Q
    Γ ⊢[PRAAx] le (orbitLoss (table f m r K N (pairT i x)) d k * Q)
      (unit (succ k)*one*unit l) := by
  intro l
  have e : Γ ⊢[PRAAx] orbitLoss (inst2 (tables f) i (tableData m r K N x)) d k ≐
      orbitLoss (table f m r K N (pairT i x)) d k := by
    ipra_congr (orbitLoss (var 0) (var 1) (var 2) : PTm 3)
      with [tables_at f m r K N x i,.eqRefl d,.eqRefl k] using [subst_orbitLoss]
  exact le_congr (congrMul e (.eqRefl _)) (.eqRefl _)
    (shared_loss (tables f) (tableData m r K N x) d k Q (le_refl one) hi)

theorem row_total (t : PTm n) (hq : Γ ⊢[PRAAx] le one Q) (hi : Γ ⊢[PRAAx] lt i M)
    (hs : Γ ⊢[PRAAx] shape f m r N (pairT i x))
    (hc : Γ ⊢[PRAAx] centered f N (pairT i x)) :
    let K := commonOrder f N M x Q
    let d := degree m r K
    let k := binaryLength d
    let L := unit (succ k)
    let l := gridPrecision f m r K N M x Q
    (Γ ⊢[PRAAx] observations f F (K+t) N (pairT i x) k l y zero Q) →
    (Γ ⊢[PRAAx] distanceBounded (timesCount L (point (central f N (pairT i x))))
      (sum F L y) (L*(num 3*one)) Q) := by
  intro K d k L l h
  have fit := exponential_observations hq (cost_le_largest (fstT f) N x hi)
    (cost_le_largest (sndT f) N x hi) hs hc
    (MetricTactics.distance_refl (z := point (central f N (pairT i x))) hq) h
  exact approximation_total hq (samples_exceed_degree d)
    (shared_fine (tables f) M (tableData m r K N x) d k Q)
    (table_loss f m r K N x d k Q hi) fit

#print axioms table_loss
#print axioms row_total

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
