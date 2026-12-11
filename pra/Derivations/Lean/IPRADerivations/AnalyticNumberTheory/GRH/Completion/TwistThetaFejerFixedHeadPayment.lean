import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerFixedHead

/-! Dyadic accuracy of the Fejér seam approximation with a fixed
Gaussian head. The head, angular collar, and mode count can be paid
before the period grid and its phase clock are chosen. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerFixedHeadPayment

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierPeriodization (period periodBody)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaFejerApproximation (convolution)
open TwistThetaFejerCyclicSupport (farWeightNumerator)
open TwistThetaFejerFixedHead (headNorm nearNumerator nearDenominator periodization_seam_fixed_head)
open TwistThetaGaussParseval (gramBudget)
open TwistThetaGaussianPeriodizedFejer (phaseBudget localNumerator localDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

theorem local_payment (q t c d N H : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (collar : Γ ⊢[PRAAx] le (num 32*c*N*N*unit t) H)
    (clock : Γ ⊢[PRAAx] le (num 28*N*unit t) (unit q))
    (tail : Γ ⊢[PRAAx] le (num 32*d*unit t) (c*N)) :
    Γ ⊢[PRAAx] le (nearNumerator q c d N H*unit t) (num 3*nearDenominator q c d N H) := by
  let V := unit t
  let U := unit q
  let B := localDenominator q d H
  have space : Γ ⊢[PRAAx] le (num 32*c*N*N*U*V) B := by
    change Γ ⊢[PRAAx] le (num 32*c*N*N*V) H at collar
    unfold B localDenominator
    ipra_le 𝔞 U*sl collar+𝔞 H*𝔞 U*sl hd
  have clocked : Γ ⊢[PRAAx] le (num 28*N*d*H*V) B := by
    unfold B localDenominator
    ipra_le 𝔞 d*𝔞 H*sl clock
  have head : Γ ⊢[PRAAx] le (localNumerator q c d N H*V) (two*B) := by
    unfold localNumerator
    ipra_le sl space+sl clocked
  unfold nearNumerator nearDenominator
  change Γ ⊢[PRAAx] le
    ((localNumerator q c d N H*(c*N)+num 32*d*B)*V) (num 3*(B*(c*N)))
  ipra_le 𝔞 c*𝔞 N*sl head+𝔞 B*sl tail

/-- Charge the three parts of a fixed-head convolution error to one
clock. Only the local variation and uniform amplitude of the row enter
the estimate, so the same argument applies at every residue. -/
theorem convolution_paid (x y s t P M H A E B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (localPay : Γ ⊢[PRAAx] le (E*unit t) (num 3*B))
    (far : Γ ⊢[PRAAx] le (farWeightNumerator H*(two*A)*unit t) M)
    (mass : Γ ⊢[PRAAx] le (A*((M*M)*gramBudget P)*unit t) (unit s)) :
    let U := (M*P)*unit s
    let G := (M*M)*gramBudget P
    let C := (E*(G+U))*(M*one)+(farWeightNumerator H*(two*A))*(B*U)
    let T := (B*U)*(M*one)
    (Γ ⊢[PRAAx] distanceBounded x y (C*(one*U)+(A*G)*T) (T*(one*U))) →
      (Γ ⊢[PRAAx] distanceBounded x y (num 8) (unit t)) := by
  intro U G C T raw
  let V := unit t
  have hU := positive_product (Γ := Γ) _ _ (positive_product _ _ hM hP) (unit_positive s)
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ (positive_product _ _ hB hU)
    (positive_product _ _ hM (le_refl one))
  have hAV := positive_product (Γ := Γ) A V hA (unit_positive t)
  have kernel : Γ ⊢[PRAAx] le (A*G*V) U := by
    have base := positive_product (Γ := Γ) M P hM hP
    have grow := le_congr (one_mul (unit s)) (.eqRefl _) (mul_le_mul_right (unit s) base)
    exact le_trans mass grow
  have sumMass : Γ ⊢[PRAAx] le (G+U) (two*U) := by
    ipra_le sl kernel+𝔞 G*sl hAV
  have nearCost : Γ ⊢[PRAAx] le (E*(G+U)*V) (num 6*(B*U)) := by
    ipra_le sl (Common.mul_le_mul localPay sumMass)
  have rowCost : Γ ⊢[PRAAx] le (C*V) (num 7*T) := by
    unfold C T
    ipra_le 𝔞 M*sl nearCost+𝔞 B*𝔞 U*sl far
  have total : Γ ⊢[PRAAx] le ((C*(one*U)+(A*G)*T)*V) (num 8*(T*(one*U))) := by
    ipra_le 𝔞 U*sl rowCost+𝔞 T*sl kernel
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hT (positive_product _ _ (le_refl one) hU))
    (unit_positive t) total raw

/-- Each of the collar, Gaussian clock, finite tail, far weight, and
kernel mass bounds is charged once to a common dyadic accuracy. -/
theorem seam_paid (p q s t P M c d N L H : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] le one c)
    (hd : Γ ⊢[PRAAx] le one d) (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (size : Γ ⊢[PRAAx] le M P) (clock : Γ ⊢[PRAAx] le (separationPrecision P) s)
    (budget : Γ ⊢[PRAAx] phaseBudget p s P M H)
    (hour : Γ ⊢[PRAAx] le (two*c*((N+L)*(N+L))) (unit q))
    (collar : Γ ⊢[PRAAx] le (num 32*c*N*N*unit t) H)
    (localClock : Γ ⊢[PRAAx] le (num 28*N*unit t) (unit q))
    (tail : Γ ⊢[PRAAx] le (num 32*d*unit t) (c*N))
    (far : Γ ⊢[PRAAx] le (farWeightNumerator H*(two*headNorm N d)*unit t) M)
    (mass : Γ ⊢[PRAAx] le (headNorm N d*((M*M)*gramBudget P)*unit t) (unit s)) :
    Γ ⊢[PRAAx] distanceBounded
      (convolution periodBody p P M (GaussianFourierPeriodization.data q c d P (N+L))) (period q c d P (N+L) zero)
      (num 8) (unit t) := by
  have hB : Γ ⊢[PRAAx] le one (nearDenominator q c d N H) := by
    ipra_pos with [hc, hd, hN, hH, unit_positive q] using [nearDenominator, localDenominator]
  have hA : Γ ⊢[PRAAx] le one (headNorm N d) := by ipra_pos with [hN] using [headNorm]
  exact convolution_paid _ _ s t P M H _ _ _ hP hM hA hB (local_payment q t c d N H hd collar localClock tail)
    far mass (periodization_seam_fixed_head p q s P M c d N L H hP hM hc hd hN hH size clock budget hour)

#print axioms local_payment
#print axioms convolution_paid
#print axioms seam_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerFixedHeadPayment
