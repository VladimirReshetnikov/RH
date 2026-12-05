import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-! Separate the dependence on the coarse denominator from the
normalized moment error. A bound on the actual normalized total
amplitude pays the geometric error with a fine numerator that
depends on the cutoff-to-grid ratio. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNormalizedErrorPayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerDifference (budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernelCost (N A K : PTm n) : PTm n := budget (N+N) (N*(N*A)) K

/-- The geometric kernel error is homogeneous of degree K+1 in the
horizon, including the zero-order case where its numerator is zero. -/
theorem kernel_cost_at_ratio (N S T A K : PTm n) (hN : Γ ⊢[PRAAx] le N (S*T)) :
    Γ ⊢[PRAAx] le (kernelCost N A K) (pw S (succ K)*kernelCost T A K) := by
  refine .orE (zero_or_succ K) ?_ ?_
  ·
    let Δ := (K ≐ zero) :: Γ
    have termZero : Δ ⊢[PRAAx] kernelCost N A K ≐ zero :=
      (congrMul (congrMul (Prf.hyp0 : Δ ⊢[PRAAx] K ≐ zero) (.eqRefl _)) (.eqRefl _)).eqTrans
        ((congrMul (zero_mul _) (.eqRefl _)).eqTrans (zero_mul _))
    exact le_congr termZero.eqSymm (.eqRefl _) (zero_le _)
  · let Δ := (K ≐ succ (pred K)) :: Γ
    let j := pred K
    let R := T+T
    let X := T*(T*A)
    have hp : Δ ⊢[PRAAx] K ≐ succ j := Prf.hyp0
    have doubled : Δ ⊢[PRAAx] le (N+N) (S*R) :=
      le_congr (.eqRefl _) (mul_add S T T).eqSymm (add_le_add₂ hN.wk hN.wk)
    have sq : Δ ⊢[PRAAx] le (N*(N*A)) ((S*T)*((S*T)*A)) :=
      Common.mul_le_mul hN.wk (mul_le_mul_right A hN.wk)
    have raw := Common.mul_le_mul (mul_le_mul_left K (pw_le_pw j doubled)) sq
    have scale : Δ ⊢[PRAAx] pw S (succ K) ≐ (pw S j*S)*S :=
      (pw_succ S K).eqTrans (congrMul
        ((congrAp2 powF hp (.eqRefl S)).eqTrans (pw_succ S j)) (.eqRefl S))
    have collected : Δ ⊢[PRAAx] (K*pw (S*R) j)*((S*T)*((S*T)*A)) ≐
        pw S (succ K)*kernelCost T A K := by
      apply (congrMul (congrMul (.eqRefl K) (pw_mul_bases S R j)) (.eqRefl _)).eqTrans
      refine (show Δ ⊢[PRAAx] (K*(pw S j*pw R j))*((S*T)*((S*T)*A)) ≐
        ((pw S j*S)*S)*(K*pw R j*X) from by dsimp [X]; ipra_ring).eqTrans ?_
      exact congrMul scale.eqSymm (.eqRefl _)
    exact le_congr (.eqRefl _) collected raw

/-- Cancel the coarse powers in the normalized geometric error.
The bound C is for the normalized total amplitude U*W/V. -/
theorem geometric_payment (N S T Q U V W C L A K : PTm n)
    (hN : Γ ⊢[PRAAx] le N (S*T)) (hMass : Γ ⊢[PRAAx] le (U*W) (C*V)) :
    let G := (V*pw S K)*(S*Q)
    let B := C*pw L K*kernelCost T A K
    Γ ⊢[PRAAx] le (((U*pw L K)*(W*kernelCost N A K))*Q) (B*G) := by
  intro G B
  have detail := mul_le_mul_right (pw L K*Q) (Common.mul_le_mul hMass (kernel_cost_at_ratio N S T A K hN))
  have read : Γ ⊢[PRAAx] ((C*V)*(pw S (succ K)*kernelCost T A K))*(pw L K*Q) ≐ B*G := by
    refine (congrMul (congrMul (.eqRefl _) (congrMul (pw_succ S K) (.eqRefl _))) (.eqRefl _)).eqTrans ?_
    unfold B G
    ipra_ring
  exact le_congr (by ipra_ring) read detail

/-- For a Taylor row error E/Q^(K+1), both errors are now on the fine
denominator Q. The bound on the radius contains no coarse denominator. -/
theorem normalized_chart_payment (z w N S T Q U V W C L A K E : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q) (hV : Γ ⊢[PRAAx] le one V)
    (hN : Γ ⊢[PRAAx] le N (S*T)) (hMass : Γ ⊢[PRAAx] le (U*W) (C*V)) :
    let G := (V*pw S K)*(S*Q)
    let J := pw Q (succ K)
    let A₀ := (U*pw L K)*(W*kernelCost N A K)
    let B₀ := pw two K*E
    (Γ ⊢[PRAAx] distanceBounded z w (A₀*J+(pw Q K*B₀)*G) (G*J)) →
    (Γ ⊢[PRAAx] distanceBounded z w (C*pw L K*kernelCost T A K+B₀) Q) := by
  intro G J A₀ B₀ near
  let A₁ := C*pw L K*kernelCost T A K
  have hG := positive_product _ _ (positive_product _ _ hV (pw_one_le hS K))
    (positive_product _ _ hS hQ)
  have hJ := pw_one_le hQ (succ K)
  have geom : Γ ⊢[PRAAx] le ((A₀*Q)*J) ((A₁*G)*J) :=
    mul_le_mul_right J (geometric_payment N S T Q U V W C L A K hN hMass)
  have rows : Γ ⊢[PRAAx] ((pw Q K*B₀)*G)*Q ≐ (B₀*G)*J :=
    (by ipra_ring : Γ ⊢[PRAAx] ((pw Q K*B₀)*G)*Q ≐ (B₀*G)*(pw Q K*Q)).eqTrans
      (congrMul (.eqRefl _) (pw_succ Q K).eqSymm)
  have pay : Γ ⊢[PRAAx] le ((A₀*J+(pw Q K*B₀)*G)*Q) ((A₁+B₀)*(G*J)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ geom
      (le_congr rows.eqSymm (.eqRefl _) (le_refl _)))
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hG hJ) hQ pay near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNormalizedErrorPayment
