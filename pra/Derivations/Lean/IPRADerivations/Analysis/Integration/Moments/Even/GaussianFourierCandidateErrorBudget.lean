import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierGaussianRecurrence

/-! A common frequency panel count and clock pay the comparison
Gaussian's local error at every node of the finite frequency mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierCandidateErrorBudget

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierGaussianRecurrence (gaussian gaussian_recurrence multiplier multiplier_bound)
open GaussianNameRingLaws (three)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private def denominatorScale (b₀ c : PTm n) : PTm n := (num 4*c)*(b₀*b₀)
private def cellCost (e b₀ c d : PTm n) : PTm n :=
  let A := num 3*d*e
  let B := denominatorScale b₀ c
  (num 3*(A*A)+num 3*d*B)*(e*e)

def candidateCost (t L e b₀ c d : PTm n) : PTm n := two*L*cellCost e b₀ c d*unit t
def candidateClockCost (t L F : PTm n) : PTm n := num 40*L*F*unit t
def stepSizeCost (e d : PTm n) : PTm n := num 3*d*(e*e)

ipra_subst candidateCost [cellCost, denominatorScale, unit, pw, subst_ap2, PTm.subst_num,
  two, one, PTm.subst_succ, PTm.subst_zero]
ipra_subst candidateClockCost [unit, pw, subst_ap2, PTm.subst_num]
ipra_subst stepSizeCost [PTm.subst_num]

set_option maxHeartbeats 500000 in
/-- At every frequency admitted by the one mesh, the multiplier is
contractive and the comparison Gaussian's step costs at most `1/(F*2^t)`. -/
theorem funded_gaussian_step (t p k e b₀ c d F Z L : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hb₀ : Γ ⊢[PRAAx] le one b₀) (hF : Γ ⊢[PRAAx] le one F)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le k (e*F))
    (stepPay : Γ ⊢[PRAAx] le (stepSizeCost e d) F)
    (meshPay : Γ ⊢[PRAAx] le (candidateCost t L e b₀ c d) F)
    (clockPay : Γ ⊢[PRAAx] le (candidateClockCost t L F) (unit p))
    (anchor : Γ ⊢[PRAAx] bounded Z L one) :
    let b := b₀*F
    let w := multiplier k e b c d
    Γ ⊢[PRAAx] bounded w one one ⋏ distanceBounded (gaussian p (k+e) b c d Z)
      (qmul w (gaussian p k b c d Z)) one (F*unit t) := by
  intro b w
  let M := num 3*e*F
  let D := (num 4*c)*(b*b)
  let S := d*M
  let B := denominatorScale b₀ c
  let J := F*F
  let P := unit p
  let W := F*unit t
  let K := D*D*P
  let R := L*((three*(S*S)+three*d*D)*(e*e)*P)
  let Q := L*(num 20*(D*D))
  have hb := positive_product (Γ := Γ) b₀ F hb₀ hF
  have four : Γ ⊢[PRAAx] le one (num 4 : PTm n) := by ipra_le 3
  have hD := positive_product (Γ := Γ) _ _ (positive_product _ _ four hc) (positive_product _ _ hb hb)
  have hK := positive_product (Γ := Γ) _ _ (positive_product _ _ hD hD) (unit_positive p)
  have hW := positive_product (Γ := Γ) F (unit t) hF (unit_positive t)
  have cap : Γ ⊢[PRAAx] le (two*k+e) M := by
    have endStep := le_congr (Common.mul_one_right e) (.eqRefl (e*F)) (mul_le_mul_left e hF)
    exact le_congr (.eqRefl _) (by unfold M; ipra_ring) (add_le_add₂ (mul_le_mul_left two hk) endStep)
  have step : Γ ⊢[PRAAx] le (d*(e*M)) J :=
    le_congr (by unfold stepSizeCost M; ipra_ring) (.eqRefl J) (mul_le_mul_right F stepPay)
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (positive_product _ _ four hc)
    (positive_product _ _ hb₀ hb₀)
  have reach : Γ ⊢[PRAAx] le J D :=
    le_congr (one_mul J) (by unfold D B denominatorScale J b; ipra_ring) (mul_le_mul_right J hB)
  have small := le_trans (le_trans (mul_le_mul_left d (mul_le_mul_left e cap)) step) reach
  have hC := positive_product (Γ := Γ) _ _ (positive_product _ _ Common.one_le_two hc)
    (positive_product _ _ hb₀ hb₀)
  have contraction : Γ ⊢[PRAAx] le (d*e*k) ((two*c)*(b*b)) := by
    have driftCap : Γ ⊢[PRAAx] le (d*e*k) (d*(e*M)) := by
      have first : Γ ⊢[PRAAx] le k (two*k+e) :=
        le_of_eq_add (d := k+e) (by ipra_ring)
      exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (d*e) (le_trans first cap))
    exact le_trans (le_trans driftCap step)
      (le_congr (one_mul J) (by unfold J b; ipra_ring) (mul_le_mul_right J hC))
  have raw := gaussian_recurrence p k e b c d M Z L he hb hc hd cap small anchor
  have squares := Common.mul_le_mul reach reach
  have paidQuad : Γ ⊢[PRAAx] le (two*R*W) K := by
    have limit : Γ ⊢[PRAAx] le (two*R*W) ((F*F*F*F)*P) :=
      le_congr (by unfold R W D S M three candidateCost cellCost denominatorScale J b; ipra_ring)
        (by unfold J; ipra_ring) (mul_le_mul_right (F*J*P) meshPay)
    have total : Γ ⊢[PRAAx] le ((F*F*F*F)*P) K :=
      le_congr (by unfold J; ipra_ring) (.eqRefl _) (mul_le_mul_right P squares)
    exact le_trans limit total
  have paidClock : Γ ⊢[PRAAx] le (two*Q*W) K :=
    le_congr (by unfold Q W candidateClockCost; ipra_ring) (by unfold K; ipra_ring)
      (mul_le_mul_left (D*D) clockPay)
  have pay : Γ ⊢[PRAAx] le ((R+Q)*W) (one*K) := by
    apply mul_le_cancel (d' := one)
    ipra_le sl paidQuad + sl paidClock
  have finalPay : Γ ⊢[PRAAx] le ((L*((three*(S*S)+three*d*D)*(e*e)*P+num 20*(D*D)))*W) (one*K) :=
    le_congr (by unfold R Q; ipra_ring) (.eqRefl _) pay
  exact .andI (multiplier_bound k e b c d hb hc contraction)
    (distance_radius_mono _ _ _ _ _ _ hK hW finalPay raw)

#print axioms funded_gaussian_step

end LeanProofs.IPRA.Analysis.GaussianFourierCandidateErrorBudget
