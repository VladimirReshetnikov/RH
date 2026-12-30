import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianExponentialGridWeights

/-! # Recovery by a fixed weight on a common rotation grid

One scalar identity on the original weights suffices for the entire
double sum. The error depends on their total mass bound and the
requested precision, with no additional factor for the number of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 3160000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open GaussianExponentialPolynomialSum (family tableData)
open GaussianFiniteSumSquaredNorm (timesCount)
open GaussianRationalConjugation (point point_canonical)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRelativeNormAlgebra (factor_center kernelSum kernelSum_fixed weighted_errors)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M x Q R : PTm n} {b u g : PTm 2}

theorem fixed_center (a : PTm 2) (m r K N k l L : PTm n)
    (hn : Γ ⊢[PRAAx] sum (qmul (point b) u) M x ≐ qone) :
    Γ ⊢[PRAAx] sum (qmul (centers a b) (stable u)) M
      (pairT L (gridData m r K N x k l)) ≐ reference a N x := by
  have e := (stable_sum (Γ := Γ) b u M x L (tableData m r K N (circleRows k l))).eqTrans hn
  exact (factor_center (stable u) (sample_centers a b m r K N M x k l L)).eqTrans
    ((qmul_congr (.eqRefl _) e).eqTrans (qmul_one_right _ (point_canonical _)))

theorem fixed_total (a C D : PTm 2) (m r N t : PTm n)
    (hr : Γ ⊢[PRAAx] le one R) (hq : Γ ⊢[PRAAx] le one Q)
    (cap : Γ ⊢[PRAAx] weightBounds u g M x R)
    (hn : Γ ⊢[PRAAx] sum (qmul (point b) u) M x ≐ qone) :
    let f := family a b C D
    let L := gridSize f m r N M x Q
    let s := input f m r N M x Q t
    Γ ⊢[PRAAx] distanceBounded (timesCount L (reference a N x))
      (kernelSum (sample f) (stable u) tag L M s)
      (ap2 (sumF g) M x * (L*(num 3*one))) (R*Q) := by
  intro f L s
  let K := initialOrder f m r N M x Q+t
  let k := gridHeight f m r N M x Q
  let l := fine f m r N M x Q
  let v := tableData m r K N (circleRows k l)
  have h := weighted_errors hr hq (sample_weighted_errors a b C D m r N t hq cap)
  exact distance_congr (qmul_congr (.eqRefl _) (fixed_center a m r K N k l L hn))
    (kernelSum_fixed (sample f) (stable_fixed u L M x v)).eqSymm
    (congrMul (stable_mass g M x L v) (.eqRefl _)) (.eqRefl _) h

theorem fixed_recovery (a C D : PTm 2) (m r N t : PTm n)
    (hr : Γ ⊢[PRAAx] le one R) (hq : Γ ⊢[PRAAx] le one Q)
    (cap : Γ ⊢[PRAAx] weightBounds u g M x R)
    (hn : Γ ⊢[PRAAx] sum (qmul (point b) u) M x ≐ qone) :
    let q := succ (num 3*ap2 (sumF g) M x*Q)
    let f := family a b C D
    let L := gridSize f m r N M x q
    let s := input f m r N M x q t
    Γ ⊢[PRAAx] distanceBounded (timesCount L (reference a N x))
      (kernelSum (sample f) (stable u) tag L M s) L Q := by
  intro q f L s
  have pos : Γ ⊢[PRAAx] le one q := Common.one_le_succ _
  have h := fixed_total a C D m r N t hr pos cap hn
  have room := le_trans (le_succ_self (num 3*ap2 (sumF g) M x*Q))
    (le_congr (one_mul q) (.eqRefl _) (mul_le_mul_right q hr))
  exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ hr pos) hq
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left L room)) h

#print axioms fixed_center
#print axioms fixed_total
#print axioms fixed_recovery

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
