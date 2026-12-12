import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianSignedJetNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianSignedBox

/-! Read the chosen rounded Gaussian's entire signed quadrature at its
own native box and density clocks. Its mass bound comes from the
computed H^J enclosure rather than an extra integral premise. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedJetObservation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianFastValueCut (exponent)
open GaussianGammaCanonicalExponent (constant_at)
open GaussianNameArithmetic (multiplyModulus)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianNamedFiniteProductFamily (radius)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (power bound_congr)
open GaussianRationalRiemannRefinement (weight)
open GaussianReconstructionRoots (norm_from_distance)
open TerminalSchurGaussianComplexMass
  (boxF data densityF densityPoint componentClock pairClock complexF complexPoint)
open TerminalSchurGaussianGridRadialRate (error)
open TerminalSchurGaussianMassReserve (precision)
open TerminalSchurGaussianScale (scaleNumerator)
open TerminalSchurGaussianSignedJetQuadrature (hypotheses)
open TerminalSchurGaussianTensorMass (axisF axisPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Direct magnitude bound on the original named normalized Gaussian
box observation, with the rounded mass and name errors paid separately. -/
theorem box_bound (H J t x p : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    let s := precision H J t
    let a := unit s
    let b := scaleNumerator H s
    Γ ⊢[PRAAx] bounded (ap2 boxF p (data a b J x))
      (two*unit t+(pw H J*unit t+one)*unit p) (unit p*unit t) := by
  intro s a b
  let N := pw (b*b) J
  let B := pw (a*a) J
  let U := unit t
  let C := pw H J*U+one
  let v := GaussianPositiveRationalLogarithm.fraction N B
  have fund := TerminalSchurGaussianMassReserve.bounds H J t hH
  have hB : Γ ⊢[PRAAx] le one B := fund.andE₂.andE₂.andE₁
  have hU := unit_positive (Γ := Γ) t
  have fixed : Γ ⊢[PRAAx] bounded v N B :=
    bound_congr (GaussianEulerDecayFactorBounds.fraction_is_radius_point N B hB).eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianDominantPairAlgebra.radius_bounded N B hB)
  have priced : Γ ⊢[PRAAx] bounded v C U :=
    bounded_radius_mono _ _ _ _ _ hB hU (le_congr (.eqRefl _) (mul_comm B C) fund.andE₂.andE₂.andE₂.andE₂.andE₂) fixed
  have mass := TerminalSchurGaussianMajorant.mass H J t x hH
  have close := distance_congr (.eqRefl _) (constant_at p v) (.eqRefl _) (.eqRefl _)
    (cross_diagonal_at p mass.andE₁)
  exact norm_from_distance _ _ two (unit p) C U (unit_positive p) hU close priced

private theorem query_floor (a b J x p : PTm n) :
    let j := componentClock a b J x p
    let u := exponent (multiplyModulus axisF axisF (axisPoint a b) (axisPoint a b)) j
    let k := GaussianEvenMomentWholeLine.clock u
    Γ ⊢[PRAAx] le p (GaussianEvenMomentWholeLine.query k zero (a*a) (b*b)) := by
  intro j u k
  have base : Γ ⊢[PRAAx] le p (pairClock a b J x p) :=
    GaussianNamedFiniteProductName.clock_later J (radius complexF (var 1) J (complexPoint a b x)) one p
  have hj : Γ ⊢[PRAAx] le (pairClock a b J x p) j := le_add_right _ _
  have hu : Γ ⊢[PRAAx] le j u := le_add_right _ _
  have hu' : Γ ⊢[PRAAx] le u (succ k) := by ipra_le! using [k,GaussianEvenMomentWholeLine.clock]
  have hq : Γ ⊢[PRAAx] le (succ k) (GaussianEvenMomentWholeLine.query k zero (a*a) (b*b)) :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  exact le_trans base (le_trans hj (le_trans hu (le_trans hu' hq)))

/-- The native signed Gaussian-scale observation bounds the integral
sample of the conjugated jet on that very grid. The only remaining
input is its original per-node radial norm estimate. -/
theorem observed (f A B : PTm 2) (H J t p x xπ : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    let s := precision H J t
    let a := unit s
    let b := scaleNumerator H s
    let j := componentClock a b J xπ p
    let u := exponent (multiplyModulus axisF axisF (axisPoint a b) (axisPoint a b)) j
    let k := GaussianEvenMomentWholeLine.clock u
    let c := a*a
    let d := b*b
    let M := GaussianEvenMomentWholeLine.count k zero c d
    let C := GaussianEvenMomentWholeLine.span k zero c d
    let E := GaussianEvenMomentWholeLine.lowerDenominator k zero c d
    let S := power (ap2 densityF j (densityPoint xπ)) J
    let D := two*J
    let W := power (weight C E M) D
    let N := pw (two*M) D
    let B₀ := unit p*unit t
    let A₀ := two*unit t+(pw H J*unit t+one)*unit p
    let K := unit p*pw E D
    let err := (num 5+error D)*pw (two*C) D
    (Γ ⊢[PRAAx] hypotheses f A B H D M one C E x) →
    (Γ ⊢[PRAAx] bounded (qmul (qmul S W) (sum f N x)) (err*B₀+A₀*K) (K*B₀)) := by
  intro s a b j u k c d M C E S D W N B₀ A₀ K err localRows
  let q := GaussianEvenMomentWholeLine.query k zero c d
  have hM : Γ ⊢[PRAAx] le one M := GaussianCompactRiemannName.mesh_positive _ _ _
  have hE : Γ ⊢[PRAAx] le one E := unit_positive _
  have hB₀ : Γ ⊢[PRAAx] le one B₀ := Common.one_le_mul _ _ (unit_positive p) (unit_positive t)
  have hp : Γ ⊢[PRAAx] le p q := query_floor a b J xπ p
  have eq := TerminalSchurGaussianSignedBox.sample_at (Γ := Γ) a b J xπ p
  have hm := box_bound H J t xπ p hH
  exact TerminalSchurGaussianSignedJetNorm.finite f A B H J t q p p p j M one C E x xπ A₀ B₀
    hH hM (le_refl one) hE hB₀ hp (le_refl p) (le_refl p) localRows
      (bound_congr eq (.eqRefl _) (.eqRefl _) hm)

#print axioms box_bound
#print axioms observed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedJetObservation
