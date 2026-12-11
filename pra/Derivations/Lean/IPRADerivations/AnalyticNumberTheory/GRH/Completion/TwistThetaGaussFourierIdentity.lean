import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussNonunitFrequency
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussUnitEnergy

/-! The actual native Fourier coefficient is close to the original
Gauss sum times the conjugated coefficient at every frequency. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussFourierIdentity

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelSampleProduct (sample_radius)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalConjugation (point point_bound point_congr point_zero)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product_one_left bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GeneratedExponentTables (count)
open MetricTactics (distance_zero_of_bounded)
open RawExponentTableProgram (totientT)
open RetainedCharacterCycle (modulus_at_least_two)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces)
open TwistThetaGaussFrequency (frequencySum frequencyBody gauss_unit_frequency)
open TwistThetaGaussNonunitFrequency (nonunitBudget nonunit_frequency_bound)
open TwistThetaGaussUnitEnergy
  (gaussSum gauss_sum_without_parameter frequency_bounded multiplierBudget sampleRadius transformRadius)
open TwistThetaNativeCharacterNorm (native_nonunit native_unit_square)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaResidueClasses (nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fourierUnitBudget (H : PTm n) : PTm n :=
  transformRadius H*productBudget + sampleRadius*multiplierBudget H

def fourierBudget (q d : PTm n) : PTm n := fourierUnitBudget (q*d)+nonunitBudget q d

private theorem coefficient_bounded (q o d c k : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] bounded (nativeTwist q o d c k) sampleRadius one :=
  bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product_one_left (le_refl one) (character_unit d k) (sample_radius q o c k hq ho))

/-- On an arbitrary unit frequency the conjugated twist coefficient
removes the native character multiplier at the original clock. -/
theorem fourier_identity_on_units (q o d c p k s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hu : Γ ⊢[PRAAx] gcd k (q*d) ≐ one) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    Γ ⊢[PRAAx] distanceBounded (frequencySum q o d c p k)
      (qmul (point (nativeTwist q o d c k)) (gaussSum q o d c p)) (fourierUnitBudget (q*d)) (unit s) := by
  let H := q*d
  let X := nativeTwist q o d c k
  let Y := frequencySum q o d c p k
  let τ := gaussSum q o d c p
  let Z := qmul (point X) (qmul X Y)
  have qpos := Common.pos_of_two_le hq
  have hH : Γ ⊢[PRAAx] le one H :=
    Common.one_le_mul q d (le_trans (le_succ_self one) hq) (le_trans (le_succ_self one) hd.andE₁)
  have hD := unit_positive (Γ := Γ) s
  have hY := frequency_bounded q o d c p k qpos ho hH
  have hX := coefficient_bounded q o d c k qpos ho
  have raw := gauss_unit_frequency q o d c p k s qpos ho hd hodd hu hc
  have near : Γ ⊢[PRAAx] distanceBounded (qmul X Y) τ (multiplierBudget H) (unit s) :=
    distance_congr (.eqRefl _) (gauss_sum_without_parameter q o d c p k) (.eqRefl _) (.eqRefl _) raw
  have scaled := distance_mul_left_one hD (point_bound _ _ _ (le_refl one) hX) near
  have unitNorm := native_unit_square q o d c k s hq (Common.pos_of_two_le hd.andE₁) ho hu hc
  have cancel := distance_mul_left_one hD hY unitNorm
  have left : Γ ⊢[PRAAx] qmul Y (qmul X (point X)) ≐ Z :=
    (qmul_commutative Y (qmul X (point X))).eqTrans
      ((qmul_congr (qmul_commutative X (point X)) (.eqRefl Y)).eqTrans (qmul_associative _ _ _))
  have unitRead := qmul_one_right (Γ := Γ) Y (GaussianRationalFiniteSum.sum_canonical frequencyBody H (TwistThetaGaussPermutation.data q o d c p k))
  have bridge := distance_congr left unitRead (.eqRefl _) (.eqRefl _) cancel
  exact distance_triangle_same _ _ _ _ _ _ hD (distance_symmetric _ _ _ _ hD bridge) scaled

/-- All integer frequencies of the selected primitive twist obey the
same finite conjugated-character transform identity with dyadic error. -/
theorem native_fourier_identity (Q target d c p k s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    Γ ⊢[PRAAx] distanceBounded (frequencySum q o d c p k)
      (qmul (point (nativeTwist q o d c k)) (gaussSum q o d c p)) (fourierBudget q d) (unit s) := by
  intro q o
  let τ := gaussSum q o d c p
  refine .orE (eq_or_ne (gcd k (q*d)) one) ?_ ?_
  · ipra_branch hu with [hQ, ht, hd, hodd, hc]
    have packet := selected_induces Q target hQ ht
    have qpos := Common.pos_of_one_le packet.andE₁
    have ho := packet.andE₂.andE₂.andE₁
    exact distance_radius_mono_same (unit_positive s) (le_add_right _ _)
      (fourier_identity_on_units q o d c p k s (modulus_at_least_two q o qpos ho) ho hd hodd hu hc)
  · ipra_branch hu with [hQ, ht, hd, hodd, hcop, hs, hc]
    have packet := selected_induces Q target hQ ht
    have qpos := Common.pos_of_one_le packet.andE₁
    have zeroCoeff := native_nonunit q o d c k qpos (Common.pos_of_two_le hd.andE₁) packet.andE₂.andE₂.andE₁ hu
    have zeroTerm := (qmul_congr ((point_congr zeroCoeff).eqTrans point_zero) (.eqRefl τ)).eqTrans (qmul_zero_left τ)
    have small := nonunit_frequency_bound Q target d c p k s hQ ht hd hodd hcop hu hs hc
    have hD := unit_positive (Γ := (neg (gcd k (q*d) ≐ one)) :: Γ) s
    exact distance_radius_mono_same hD (le_add_left _ _)
      (distance_congr (.eqRefl _) zeroTerm.eqSymm (.eqRefl _) (.eqRefl _) (distance_zero_of_bounded hD small))

#print axioms native_fourier_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussFourierIdentity
