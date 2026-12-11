import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentRelation

/-! Explicit common inner and outer endpoints, panel count and dyadic
clock for the finite bilateral Fourier moment relation. The endpoints
tend respectively to zero and infinity. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierCofinalMoments

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierGridRate (intercept curvature rounding panels)
open GaussianFourierMomentGrid (zeroMoment firstMoment)
open GaussianFourierMomentRelation (funded_fourier_moment_relation)
open GaussianFourierPhasePoint (point)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded qsub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftDenominator (t k : PTm n) : PTm n := one+(one+num 18*k)*unit t
def rightHeight (t d : PTm n) : PTm n := num 6*d*unit t
def widthNumerator (t k d : PTm n) : PTm n := leftDenominator t k*rightHeight t d

def phaseRadius (t k d : PTm n) : PTm n := succ (k*(one+widthNumerator t k d))
def gridCount (t k b c d : PTm n) : PTm n :=
  panels t (phaseRadius t k d) k b one (widthNumerator t k d) (leftDenominator t k) c d

def gridClock (t k b c d : PTm n) : PTm n :=
  let N := gridCount t k b c d
  let B := leftDenominator t k*N
  let D := d*(B*B)
  exponent (rounding (phaseRadius t k d)*N+num 12*D) (succ t)

theorem endpoints_cofinal (t k d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (unit t) (leftDenominator t k) ⋏
      le (unit t*leftDenominator t k) (one+widthNumerator t k d) := by
  have left : Γ ⊢[PRAAx] le (unit t) (leftDenominator t k) :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (le_add_right one (num 18*k))))
      (le_add_left _ _)
  have h6 : Γ ⊢[PRAAx] le one (num 6 : PTm n) := by ipra_le 5
  have grow : Γ ⊢[PRAAx] le (unit t) (rightHeight t d) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (positive_product _ _ h6 hd))
  have right : Γ ⊢[PRAAx] le (unit t*leftDenominator t k) (one+widthNumerator t k d) :=
    le_trans (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left _ grow)) (le_add_left _ _)
  exact .andI left right

private theorem outer_paid (t p D T : PTm n)
    (size : Γ ⊢[PRAAx] le (num 6*D*unit t) T)
    (sample : Γ ⊢[PRAAx] le (num 12*D*unit t) (unit p)) :
    Γ ⊢[PRAAx] le ((num 3*D*(unit p+two*T))*unit t) (T*unit p) := by
  have left := mul_le_mul_right (unit p) size
  have right := mul_le_mul_left T sample
  have bounded : Γ ⊢[PRAAx] le (two*((num 3*D*(unit p+two*T))*unit t)) (two*(T*unit p)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ left right)
  exact mul_le_cancel (d' := one) bounded

/-- A concrete sequence of expanding, refining grids realizes the
bilateral Gaussian Fourier moment relation to the prescribed dyadic
accuracy. -/
theorem cofinal_fourier_moment_relation (s k b c d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let t := s+num 3
    let E := leftDenominator t k
    let C := widthNumerator t k d
    let R := phaseRadius t k d
    let N := gridCount t k b c d
    let p := gridClock t k b c d
    let mass := qadd (zeroMoment false p R k b one C E N c d) (zeroMoment true p R k b one C E N c d)
    let first := qsub (firstMoment false p R k b one C E N c d) (firstMoment true p R k b one C E N c d)
    Γ ⊢[PRAAx] bounded (qadd (qmul (point false k b) mass) (qmul (decayPoint (two*c) d) first))
      one (unit s) := by
  intro t E C R N p mass first
  let H := rightHeight t d
  let B := E*N
  let D := d*(B*B)
  let X := (one+C)*N
  let T := c*(X*X)
  let U := unit t
  let M := intercept one C
  let K := c*(C*M)
  let L := k*C
  let F := curvature R k b one C E c d
  have hU := unit_positive (Γ := Γ) t
  have h6 : Γ ⊢[PRAAx] le one (num 6 : PTm n) := by ipra_le 5
  have hH : Γ ⊢[PRAAx] le one H := positive_product _ _ (positive_product _ _ h6 hd) hU
  have hE : Γ ⊢[PRAAx] le one E := le_add_right one _
  have hC : Γ ⊢[PRAAx] le one C := positive_product _ _ hE hH
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have hN : Γ ⊢[PRAAx] le one N := le_add_right one _
  have hB := positive_product (Γ := Γ) E N hE hN
  have hD := positive_product (Γ := Γ) _ _ hd (positive_product B B hB hB)
  have radius : Γ ⊢[PRAAx] le (k*(one+C)) (R*(b*E)) :=
    le_trans (le_succ_self _) (le_congr (Common.mul_one_right R) (.eqRefl _)
      (mul_le_mul_left R (positive_product _ _ hb hE)))
  have budget : Γ ⊢[PRAAx] le ((K+L+F)*unit (succ t)) N := le_add_left _ _
  have mesh : Γ ⊢[PRAAx] le (F*unit (succ t)) N :=
    le_trans (mul_le_mul_right _ (le_add_left F (K+L))) budget
  have fitK : Γ ⊢[PRAAx] le K N :=
    le_trans (le_congr (Common.mul_one_right K) (.eqRefl _) (mul_le_mul_left K (unit_positive (succ t))))
      (le_trans (mul_le_mul_right _ (le_trans (le_add_right K L) (le_add_right _ F))) budget)
  have fitL : Γ ⊢[PRAAx] le L N :=
    le_trans (le_congr (Common.mul_one_right L) (.eqRefl _) (mul_le_mul_left L (unit_positive (succ t))))
      (le_trans (mul_le_mul_right _ (le_trans (le_add_left L K) (le_add_right _ F))) budget)
  have small : Γ ⊢[PRAAx] le (c*(C*(M*N))) D := by
    have h := positive_product (Γ := Γ) _ _ hd (positive_product E E hE hE)
    exact le_trans (le_congr (by unfold K; ipra_ring) (.eqRefl _) (mul_le_mul_right N fitK))
      (le_congr (one_mul _) (by unfold D B; ipra_ring) (mul_le_mul_right (N*N) h))
  have phaseSmall : Γ ⊢[PRAAx] le (k*C) (b*B) :=
    le_trans fitL (le_congr (one_mul N) (by unfold B; ipra_ring) (mul_le_mul_right N (positive_product _ _ hb hE)))
  have both : Γ ⊢[PRAAx] le ((rounding R*N+num 12*D)*unit (succ t)) (unit p) :=
    query_budget _ _
  have clock : Γ ⊢[PRAAx] le (rounding R*N*unit (succ t)) (unit p) :=
    le_trans (mul_le_mul_right _ (le_add_right _ _)) both
  have scale := GaussianExponentialReference.unit_monotone (le_succ_self (Γ := Γ) t)
  have sample : Γ ⊢[PRAAx] le (num 12*D*U) (unit p) :=
    le_trans (mul_le_mul_left _ scale) (le_trans (mul_le_mul_right _ (le_add_left _ _)) both)
  have inner : Γ ⊢[PRAAx] le ((num 18*(k*one))*U) (b*E) :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _)
      (le_trans (mul_le_mul_right U (le_add_left (num 18*k) one)) (le_add_left _ one)))
      (le_congr (one_mul E) (.eqRefl _) (mul_le_mul_right E hb))
  have reach : Γ ⊢[PRAAx] le (H*B) X :=
    le_congr (by dsimp only [C, widthNumerator, H, E, B]; ipra_ring) (.eqRefl _)
      (mul_le_mul_right N (le_add_left C one))
  have growB : Γ ⊢[PRAAx] le B (H*B) :=
    le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B hH)
  have wide : Γ ⊢[PRAAx] le (num 6*D*U) T :=
    le_congr (by dsimp only [H, rightHeight, D, U]; ipra_ring) (.eqRefl _)
      (le_trans (mul_le_mul_left (H*B) growB)
        (le_trans (Common.mul_le_mul reach reach)
          (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (X*X) hc))))
  have raw := funded_fourier_moment_relation t p R k b one C E N c d
    hR hb (le_refl one) hC hE hN hc hd radius small phaseSmall mesh clock inner (outer_paid t p D T wide sample)
  have step : Γ ⊢[PRAAx] unit t ≐ num 8*unit s :=
    (pw_add two s (num 3)).eqTrans ((congrMul (.eqRefl _) (pw_numeral 2 3)).eqTrans (mul_comm _ _))
  have pay : Γ ⊢[PRAAx] le (num 5*unit s) (one*unit t) :=
    le_congr (.eqRefl _) (step.eqSymm.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right _ (by ipra_le 3))
  exact bounded_radius_mono _ _ _ _ _ hU (unit_positive s) pay raw

#print axioms cofinal_fourier_moment_relation

end LeanProofs.IPRA.Analysis.GaussianFourierCofinalMoments
