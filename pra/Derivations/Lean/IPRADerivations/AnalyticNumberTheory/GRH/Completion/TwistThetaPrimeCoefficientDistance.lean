import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCandidateReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCharacterAmplitudes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalCoefficientDistance

/-! A uniform coefficient discrepancy bounds the distance between the
finite theta sums at each of the original prime candidates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimeCoefficientDistance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance term_distance_at sum_distance)
open GaussianRationalFiniteSum (sum)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)
open JacobiCharacter (positive negative parts_bounded)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCandidateReadback
  (primeCharacter primeThetaBody prime_body_at theta_sum_at_candidate)
open TwistThetaCharacterAmplitudes (characterData characterBody rawCharacterBody mobiusCharacterBody
  rawMobiusCharacterBody character_terms_distance mobius_character_terms_distance)
open TwistThetaOriginalCoefficientDistance (original_coefficient_distance)
open TwistThetaOriginalCoefficients (originalBody originalData subst_originalData)
open TwistThetaOrdinaryAmplitudes (signed_point_bounded)
open TwistThetaPairExpansion (thetaBody rowData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prime_character_bounded (q d : PTm n) :
    Γ ⊢[PRAAx] bounded (primeCharacter q d) one one := by
  ipra_rcases (parts_bounded (Γ := Γ) q d) as ⟨hp, hn⟩
  exact signed_point_bounded _ _ one
    (ad_le_of (le_trans hp (le_add_left _ _)) (le_trans hn (le_add_left _ _)))

private theorem prime_coefficient_distance (f g : PTm 2) (q i x y A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (inst2 f i x) (inst2 g i y) A D) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (primeThetaBody f) i (pairT q x)) (inst2 (primeThetaBody g) i (pairT q y)) A D := by
  let C := primeCharacter q (succ i)
  have left := (prime_body_at (Γ := Γ) f q x i).eqTrans (qmul_commutative (inst2 f i x) C)
  have right := (prime_body_at (Γ := Γ) g q y i).eqTrans (qmul_commutative (inst2 g i y) C)
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound C _ _ _ _ hD (prime_character_bounded q (succ i)) h)

/-- The finite sums with the original weight program and prime Jacobi
rows have distance at most `N*A/D` from an amplitude error of `A/D`. -/
theorem prime_sum_distance (f g : PTm 2) (N q U V j p x y z A D : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] termsDistance f g N x y A D) :
    Γ ⊢[PRAAx] distanceBounded
      (sum (primeThetaBody (originalBody f)) N (pairT q (originalData U V j p x z)))
      (sum (primeThetaBody (originalBody g)) N (pairT q (originalData U V j p y z))) (N*A) D := by
  apply sum_distance _ _ _ _ _ _ _ hD
  unfold termsDistance
  ipra_enter [hi] with [hV, hj, hD, h] using [subst_termsDistance, subst_originalData]
  exact prime_coefficient_distance _ _ _ (var 0) _ _ _ _ hD
    (original_coefficient_distance f g (var 0) _ _ _ _ _ _ _ _ _ hV hj hD
      (term_distance_at f g _ _ _ _ _ (var 0) h hi))

/-- The same discrepancy bound applies to the reflected finite sums used
in the actual detector on each marked prime in the required class. -/
theorem reflected_sum_distance_at_prime (f g : PTm 2) (N X i U V j p x y z A D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i X) (hq : Γ ⊢[PRAAx] Primes.prime (succ i))
    (hr : Γ ⊢[PRAAx] rem (succ i) (num 8) ≐ num 7)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] termsDistance f g N x y A D) :
    Γ ⊢[PRAAx] distanceBounded
      (sum (thetaBody (originalBody f)) N (rowData X i (originalData U V j p x z)))
      (sum (thetaBody (originalBody g)) N (rowData X i (originalData U V j p y z))) (N*A) D :=
  distance_congr (theta_sum_at_candidate _ N X i _ hi hq hr).eqSymm
    (theta_sum_at_candidate _ N X i _ hi hq hr).eqSymm (.eqRefl _) (.eqRefl _)
    (prime_sum_distance f g N (succ i) U V j p x y z A D hV hj hD h)

theorem retained_rounding_distance_at_prime (N X i U V j p z q ordinal c s : PTm n)
    (hi : Γ ⊢[PRAAx] lt i X) (prime : Γ ⊢[PRAAx] Primes.prime (succ i))
    (hr : Γ ⊢[PRAAx] rem (succ i) (num 8) ≐ num 7)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    let x := characterData q ordinal c s
    let theta (f : PTm 2) := sum (thetaBody (originalBody f)) N (rowData X i (originalData U V j p x z))
    Γ ⊢[PRAAx] distanceBounded (theta characterBody) (theta rawCharacterBody) N (unit s) ⋏
      distanceBounded (theta mobiusCharacterBody) (theta rawMobiusCharacterBody) N (unit s) := by
  intro x theta
  have close (f g : PTm 2) (h : Γ ⊢[PRAAx] termsDistance f g N x x one (unit s)) :
      Γ ⊢[PRAAx] distanceBounded (theta f) (theta g) N (unit s) :=
    distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right N) (.eqRefl _)
      (reflected_sum_distance_at_prime f g N X i U V j p x x z one (unit s)
        hi prime hr hV hj (unit_positive s) h)
  exact .andI (close _ _ (character_terms_distance q ordinal c s N hq ho hc))
    (close _ _ (mobius_character_terms_distance q ordinal c s N hq ho hc))

#print axioms reflected_sum_distance_at_prime
#print axioms retained_rounding_distance_at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimeCoefficientDistance
