import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianExponentialReferenceEstimate

/-! # Rotation accuracy from total weight mass

Bounds g(i)/R allow the weights to shrink as the quadrature
is refined. A fixed bound G on the total suffices to prescribe
the accuracy for all rows and all later truncations. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open GaussianExponentialPolynomialSum (family)
open GaussianFiniteSumSquaredNorm (timesCount count_distance)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRelativeNormAlgebra (kernelSum)
open GaussianRationalSyntheticDivision (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b w g : PTm 2} {M x Q R G : PTm n}

def massPrecision (G Q : PTm n) := succ (num 3*G*Q)
ipra_subst massPrecision

theorem mass_recovery (a C D : PTm 2) (m r N t : PTm n)
    (hr : Γ ⊢[PRAAx] le one R) (hq : Γ ⊢[PRAAx] le one Q)
    (cap : Γ ⊢[PRAAx] weightBounds w g M x R)
    (mass : Γ ⊢[PRAAx] le (ap2 (sumF g) M x) (G*R))
    (hn : Γ ⊢[PRAAx] sum (qmul (point b) w) M x ≐ qone) :
    let q := massPrecision G Q
    let f := family a b C D
    let L := gridSize f m r N M x q
    let s := input f m r N M x q t
    Γ ⊢[PRAAx] distanceBounded (timesCount L (reference a N x))
      (kernelSum (sample f) (stable w) tag L M s) L Q := by
  intro q f L s
  have pos : Γ ⊢[PRAAx] le one q := Common.one_le_succ _
  have h := fixed_total a C D m r N t hr pos cap hn
  have fit := le_trans (le_congr (.eqRefl _) (show Γ ⊢[PRAAx] G*R*(num 3*Q) ≐ R*(num 3*G*Q) by ipra_ring)
    (mul_le_mul_right (num 3*Q) mass)) (mul_le_mul_left R (le_succ_self _))
  exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ hr pos) hq
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left L fit)) h

theorem mass_tracking (a C D : PTm 2) (m r N t y F : PTm n)
    (hr : Γ ⊢[PRAAx] le one R) (hq : Γ ⊢[PRAAx] le one Q)
    (cap : Γ ⊢[PRAAx] weightBounds w g M x R)
    (mass : Γ ⊢[PRAAx] le (ap2 (sumF g) M x) (G*R))
    (hn : Γ ⊢[PRAAx] sum (qmul (point b) w) M x ≐ qone)
    (near : Γ ⊢[PRAAx] distanceBounded y (reference a N x) F Q) :
    let q := massPrecision G Q
    let f := family a b C D
    let L := gridSize f m r N M x q
    let s := input f m r N M x q t
    Γ ⊢[PRAAx] distanceBounded (timesCount L y)
      (kernelSum (sample f) (stable w) tag L M s) (L*succ F) Q := by
  intro q f L s
  have step := mass_recovery a C D m r N t hr hq cap mass hn
  have err := distance_triangle_same _ _ _ (L*F) L Q hq (count_distance L hq near) step
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) err

#print axioms mass_recovery
#print axioms mass_tracking

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
