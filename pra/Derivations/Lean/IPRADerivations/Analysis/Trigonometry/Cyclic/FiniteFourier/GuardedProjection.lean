import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.SignedRowProjection
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Foundations.GuardedTotalization

/-! # Guarded Fourier projection of a signed row

When a preliminary test fails, return the Gaussian zero point. A successful
test retains the full precision of the normalized Fourier mean. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.FiniteFourier

open_ipra
open LeanProofs.IPRA.OrderTactics (one_le_of_ne_zero one_le_of_mul_left one_le_of_mul_right)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalHorner (qzero subst_qzero real_fraction_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def guardedMean (f : ZB) (D N x t k : PTm n) :=
  sel (eqb k zero) (signedMean f D N x t) qzero

ipra_subst guardedMean [sel,subst_eqb,subst_signedMean,subst_qzero]

theorem guardedMean_of_zero (f : ZB) (D N x t k : PTm n) (hk : Γ ⊢[PRAAx] k ≐ zero) :
    Γ ⊢[PRAAx] guardedMean f D N x t k ≐ signedMean f D N x t :=
  sel_one (eqb_of_eq hk)

theorem guardedMean_of_ne (f : ZB) (D N x t k : PTm n) (hk : Γ ⊢[PRAAx] neg (k ≐ zero)) :
    Γ ⊢[PRAAx] guardedMean f D N x t k ≐ qzero :=
  sel_zero (eqb_of_ne hk)

theorem guarded_mean (f : ZB) (D N x t k : PTm n) (hp : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] distanceBounded (guardedMean f D N x t k)
      (naturalPoint (eqb k zero * ZB.testDiv f N x D)) one (pw D N * unit t) := by
  refine .orE (eq_or_ne k zero) ?_ ?_
  · have hk : ((k ≐ zero) :: Γ) ⊢[PRAAx] k ≐ zero := Prf.hyp0
    have bit := (congrMul (eqb_of_eq hk) (.eqRefl (ZB.testDiv f N x D))).eqTrans (one_mul _)
    exact distance_congr (guardedMean_of_zero f D N x t k hk).eqSymm
      (real_fraction_congr bit.eqSymm (.eqRefl one)) (.eqRefl _) (.eqRefl _)
      (signed_mean f D N x t hp.wk)
  · have hk : (neg (k ≐ zero) :: Γ) ⊢[PRAAx] neg (k ≐ zero) := Prf.hyp0
    have bit := (congrMul (eqb_of_ne hk) (.eqRefl (ZB.testDiv f N x D))).eqTrans (zero_mul _)
    have e := (real_fraction_congr bit (.eqRefl one)).eqTrans natural_point_zero
    exact distance_congr (guardedMean_of_ne f D N x t k hk).eqSymm e.eqSymm
      (.eqRefl _) (.eqRefl _) (MetricTactics.distance_refl
        (Common.one_le_mul _ _ (pw_one_le hp.wk N) (unit_positive t)))

private theorem bit_le {x y : PTm n} (hx : Γ ⊢[PRAAx] le x one)
    (h : Γ ⊢[PRAAx] le one x ⟶ le one y) : Γ ⊢[PRAAx] le x y :=
  .orE (eq_or_ne x zero) (Common.le_of_eq_zero Prf.hyp0)
    (le_trans hx.wk (h.wk.impE (one_le_of_ne_zero Prf.hyp0)))

/-- Compare the mean with an independent zero-one test. Only its
success condition needs to agree with the two checks in the mean. -/
theorem guarded_indicator (f : ZB) (D N x t k z : PTm n) (hp : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] le z one)
    (h : Γ ⊢[PRAAx] Fm.iff (le one z)
      (le one (eqb k zero) ⋏ le one (ZB.testDiv f N x D))) :
    Γ ⊢[PRAAx] distanceBounded (guardedMean f D N x t k) (naturalPoint z) one (pw D N * unit t) := by
  have e : Γ ⊢[PRAAx] eqb k zero * ZB.testDiv f N x D ≐ z := by
    have u : Γ ⊢[PRAAx] le (eqb k zero * ZB.testDiv f N x D) one :=
      le_congr (.eqRefl _) (one_mul one)
        (Common.mul_le_mul (Common.eqb_le_one _ _) (Common.eqb_le_one _ _))
    refine le_antisymm (bit_le u ?_) (bit_le hz ?_)
    · exact .impI (h.wk.iffMpr (.andI (one_le_of_mul_left Prf.hyp0) (one_le_of_mul_right Prf.hyp0)))
    · ipra_enter [a] with [h]
      have b := h.iffMp a
      exact Common.one_le_mul _ _ b.andE₁ b.andE₂
  exact distance_congr (.eqRefl _) (real_fraction_congr e (.eqRefl one)) (.eqRefl _) (.eqRefl _)
    (guarded_mean f D N x t k hp)

theorem guarded_mean_closed (f : ZB) :
    let D : PTm 5 := succ (var 0)
    let N : PTm 5 := var 1
    let x : PTm 5 := var 2
    let t : PTm 5 := var 3
    let k : PTm 5 := var 4
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (distanceBounded (guardedMean f D N x t k)
        (naturalPoint (eqb k zero * ZB.testDiv f N x D)) one (pw D N * unit t)) :=
  closeUniv 5 (guarded_mean f _ _ _ _ _ (Common.one_le_succ _))

#print axioms guardedMean_of_zero
#print axioms guardedMean_of_ne
#print axioms guarded_mean
#print axioms guarded_indicator
#print axioms guarded_mean_closed

end LeanProofs.IPRA.Analysis.FiniteFourier
