import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyRecurrence

/-! Dyadic error accounting for the physical frequency mesh. The
moment residual is multiplied by the actual step, so its required
precision is independent of the number of frequency panels. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierFrequencyErrorBudget

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCyclicExponentialSamples (sampleBound)
open GaussianFourierFrequencyGrid (rowError rowDenominator)
open GaussianFourierFrequencyRecurrence (mass frequency_recurrence moment)
open GaussianFourierPhasePoint (point)
open GaussianEulerIntegrandName (decayPoint)
open GaussianNameRingLaws (three)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-- Budgets for the quadratic frequency error, clock error, and
first-moment residual, stated before the spatial grid is funded. -/
def frequencyCost (t R e T : PTm n) : PTm n := num 18*T*sampleBound R*((e*T)*(e*T))*unit t
def frequencyClockCost (t R F T : PTm n) : PTm n := num 18*T*(num 6*sampleBound R+num 9)*F*unit t
def residualCost (t e d : PTm n) : PTm n := num 3*e*d*unit t

ipra_subst frequencyCost [sampleBound, unit, pw, subst_ap2, PTm.subst_num]
ipra_subst frequencyClockCost [sampleBound, unit, pw, subst_ap2, PTm.subst_num]
ipra_subst residualCost [unit, pw, subst_ap2, PTm.subst_num]

set_option maxHeartbeats 500000 in
/-- Each actual Fourier frequency step can be assigned one share of
the final dyadic error, with the phase denominator `b₀*F`. -/
theorem funded_frequency_step (t s p R k e b₀ a C E N c d F T : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb₀ : Γ ⊢[PRAAx] le one b₀) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] le one a) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (width : Γ ⊢[PRAAx] le (a+C) (E*T))
    (cap : Γ ⊢[PRAAx] le ((k+e)*(a+C)) (R*((b₀*F)*E)))
    (small : Γ ⊢[PRAAx] le (e*(a+C)) ((b₀*F)*E))
    (meshPay : Γ ⊢[PRAAx] le (frequencyCost t R e T) F)
    (clockPay : Γ ⊢[PRAAx] le (frequencyClockCost t R F T) (unit p))
    (residualPay : Γ ⊢[PRAAx] le (residualCost t e d) (b₀*((two*c)*unit s)))
    (residual : Γ ⊢[PRAAx] bounded
      (qadd (qmul (point false k (b₀*F)) (mass p R k (b₀*F) a C E N c d))
        (qmul (decayPoint (two*c) d) (moment p R k (b₀*F) a C E N c d))) one (unit s)) :
    Γ ⊢[PRAAx] distanceBounded (mass p R (k+e) (b₀*F) a C E N c d)
      (qmul (mass p R k (b₀*F) a C E N c d) (qadd GaussianRationalSyntheticDivision.qone (decayPoint (d*e*k) ((two*c)*((b₀*F)*(b₀*F)))))) one (F*unit t) := by
  let b := b₀*F
  let B := E*N
  let H := b*B
  let M := (a+C)*N
  let S := sampleBound R
  let X := e*T
  let A := num 6*S+num 9
  let P := unit p
  let U := unit t
  let W := F*U
  let D := b*((two*c)*unit s)
  let K := B*rowDenominator p H
  let I := num 6*(C*N)*S*((e*M)*(e*M))*P
  let J := num 6*(C*N)*A*(H*H)
  have hb := positive_product (Γ := Γ) b₀ F hb₀ hF
  have hB := positive_product (Γ := Γ) E N hE hN
  have hH := positive_product (Γ := Γ) b B hb hB
  have hD := positive_product (Γ := Γ) b _ hb (positive_product _ _ (positive_product _ _ Common.one_le_two hc) (unit_positive s))
  have hK := positive_product (Γ := Γ) B (rowDenominator p H) hB
    (positive_product _ _ (positive_product _ _ hH hH) (unit_positive p))
  have hW := positive_product (Γ := Γ) F U hF (unit_positive t)
  have boundM : Γ ⊢[PRAAx] le M (T*B) :=
    le_congr (.eqRefl M) (by unfold B; ipra_ring) (mul_le_mul_right N width)
  have boundC : Γ ⊢[PRAAx] le (C*N) (T*B) :=
    le_trans (mul_le_mul_right N (le_add_left C a)) boundM
  have squareM : Γ ⊢[PRAAx] le ((e*M)*(e*M)) ((X*X)*(B*B)) := by
    have capM := mul_le_mul_left e boundM
    exact le_congr (.eqRefl _) (by unfold X; ipra_ring) (Common.mul_le_mul capM capM)
  have mesh : Γ ⊢[PRAAx] le (num 18*T*S*(X*X)*W) (F*F) :=
    le_congr (by unfold frequencyCost W U S X; ipra_ring) (.eqRefl _) (mul_le_mul_right F meshPay)
  have inner : Γ ⊢[PRAAx] le (F*B) H :=
    le_congr (one_mul _) (by unfold H b; ipra_ring)
      (mul_le_mul_right (F*B) hb₀)
  have spacious : Γ ⊢[PRAAx] le ((F*F)*(B*B)) (H*H) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul inner inner)
  have quad : Γ ⊢[PRAAx] le (num 3*I*W) K := by
    have first := mul_le_mul_left (num 18*S*P*W) (Common.mul_le_mul boundC squareM)
    have second := mul_le_mul_left (B*(B*B)*P) mesh
    have last := mul_le_mul_left (B*P) spacious
    change Γ ⊢[PRAAx] le (num 3*(num 6*(C*N)*S*((e*M)*(e*M))*P)*W) (B*(H*H*P))
    ipra_le sl first + sl second + sl last
  have ticking : Γ ⊢[PRAAx] le (num 18*T*A*W) P :=
    le_congr (by unfold frequencyClockCost A W S U; ipra_ring) (.eqRefl P) clockPay
  have rounded : Γ ⊢[PRAAx] le (num 3*J*W) K := by
    have first := mul_le_mul_left (num 18*A*(H*H)*W) boundC
    have second := mul_le_mul_left (B*(H*H)) ticking
    change Γ ⊢[PRAAx] le (num 3*(num 6*(C*N)*A*(H*H))*W) (B*(H*H*P))
    ipra_le sl first + sl second
  have deriv : Γ ⊢[PRAAx] le (num 3*(e*d)*W) D :=
    le_congr (by unfold residualCost W U; ipra_ring) (by unfold D b; ipra_ring) (mul_le_mul_right F residualPay)
  have paid : Γ ⊢[PRAAx] le (((I+J)*D+(e*d)*K)*W) (one*(K*D)) := by
    apply mul_le_cancel (d' := two)
    ipra_le (𝔞 D)*sl quad + (𝔞 D)*sl rounded + (𝔞 K)*sl deriv
  have raw := frequency_recurrence s p R k e b a C E N c d hR hb ha hE hN hc hd cap small residual
  have exactRadius : Γ ⊢[PRAAx] le ((two*(C*(N*rowError p R e M H))*D+(e*d)*K)*W) (one*(K*D)) :=
    le_congr (by unfold rowError I J A P three S; ipra_ring) (.eqRefl _) paid
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hK hD) hW exactRadius raw

#print axioms funded_frequency_step

end LeanProofs.IPRA.Analysis.GaussianFourierFrequencyErrorBudget
