import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianGridClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianSignedJetObservation

/-! The actual normalized signed quadrature of the conjugated jet has
magnitude at most H^J plus a prescribed dyadic tolerance. The radial
inequality is required on the same complex nodes as the observed
quadrature. Both rounding and signed-box errors are funded here. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedJetCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyModulus)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (power)
open GaussianRationalRiemannRefinement (weight)
open TerminalSchurGaussianComplexMass (densityF densityPoint componentClock)
open TerminalSchurGaussianGridRadialRate (error)
open TerminalSchurGaussianMassReserve (precision)
open TerminalSchurGaussianScale (scaleNumerator)
open TerminalSchurGaussianSignedJetQuadrature (hypotheses)
open TerminalSchurGaussianTensorMass (axisF axisPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem combine_errors (z L t p K err : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (late : Γ ⊢[PRAAx] le t p)
    (grid : Γ ⊢[PRAAx] le (err*unit t) K) :
    let V := unit p
    let U := unit t
    let B := V*U
    let A := two*U+(L*U+one)*V
    (Γ ⊢[PRAAx] bounded z (err*B+A*K) (K*B)) →
    (Γ ⊢[PRAAx] bounded z (L*U+num 4) U) := by
  intro V U B A observed
  have full : Γ ⊢[PRAAx] le one (K*B) :=
    Common.one_le_mul _ _ hK (Common.one_le_mul _ _ (unit_positive p) (unit_positive t))
  have uv : Γ ⊢[PRAAx] le U V := GaussianExponentialReference.unit_monotone late
  have mass : Γ ⊢[PRAAx] le (A*U) ((L*U+num 3)*B) := by
    dsimp only [A,B]
    ipra_le! with [mul_le_mul_left (two*U) uv]
  refine bounded_radius_mono _ _ _ _ _ full (unit_positive t) ?_ observed
  have row := mul_le_mul_right B grid
  have main := mul_le_mul_right K mass
  change Γ ⊢[PRAAx] le ((err*U)*B) (K*B) at row
  ipra_le! with [row,main]

private theorem final_radius (z L k : PTm n)
    (h : Γ ⊢[PRAAx] bounded z (L*unit (k+two)+num 4) (unit (k+two))) :
    Γ ⊢[PRAAx] bounded z (L*unit k+one) (unit k) := by
  have four : Γ ⊢[PRAAx] unit (k+two) ≐ num 4*unit k := by
    unfold unit
    ipra_pow_eq with [pw_add two k two]
  refine bounded_radius_mono _ _ _ _ _ (unit_positive _) (unit_positive k) ?_ h
  have equal : Γ ⊢[PRAAx]
      (L*unit (k+two)+num 4)*unit k ≐ (L*unit k+one)*unit (k+two) := by
    have rings : Γ ⊢[PRAAx] (L*(num 4*unit k)+num 4)*unit k ≐ (L*unit k+one)*(num 4*unit k) := by
      ipra_ring
    exact (congrMul (congrAdd (congrMul (.eqRefl L) four) (.eqRefl _)) (.eqRefl _)).eqTrans
      (rings.eqTrans (congrMul (.eqRefl _) four.eqSymm))
  exact le_congr (.eqRefl _) equal (le_refl _)

/-- The requested tolerance independently sets the two scale precision
reserves. The free extra clock allows arbitrarily late observations. -/
theorem observed (f A B : PTm 2) (H J k extra x xπ : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    let t := k+two
    let D := two*J
    let p := TerminalSchurGaussianGridClock.precision D t+extra
    let s := precision H J t
    let a := unit s
    let b := scaleNumerator H s
    let j := componentClock a b J xπ p
    let u := exponent (multiplyModulus axisF axisF (axisPoint a b) (axisPoint a b)) j
    let v := GaussianEvenMomentWholeLine.clock u
    let c := a*a
    let d := b*b
    let M := GaussianEvenMomentWholeLine.count v zero c d
    let C := GaussianEvenMomentWholeLine.span v zero c d
    let E := GaussianEvenMomentWholeLine.lowerDenominator v zero c d
    let S := power (ap2 densityF j (densityPoint xπ)) J
    let W := power (weight C E M) D
    let N := pw (two*M) D
    (Γ ⊢[PRAAx] hypotheses f A B H D M one C E x) →
    (Γ ⊢[PRAAx] bounded (qmul (qmul S W) (sum f N x)) (pw H J*unit k+one) (unit k)) := by
  intro t D p s a b j u v c d M C E S W N rows
  let T := GaussianEvenMomentWholeLine.upperEndpoint v zero c d
  let q := GaussianEvenMomentWholeLine.query v zero c d
  let K := unit q*pw E D
  let err := (num 5+error D)*pw (two*C) D
  have p_le_v : Γ ⊢[PRAAx] le p v :=
    TerminalSchurGaussianSignedJetObservation.endpoint_floor a b J xπ p
  have hb : Γ ⊢[PRAAx] le one b := (TerminalSchurGaussianScale.bounds H s hH).andE₁
  have hd : Γ ⊢[PRAAx] le one d := Common.one_le_mul _ _ hb hb
  have later : Γ ⊢[PRAAx] le p T :=
    le_trans p_le_v (GaussianEvenMomentWholeLine.endpoints_cofinal v zero c d hd).andE₂
  have span : Γ ⊢[PRAAx] le C (E*T) := by
    have endpoint : Γ ⊢[PRAAx] one+C ≐ E*T :=
      GaussianEulerQuadraticCutoffGeometry.exact_right_endpoint
        (GaussianEvenMomentIntegral.cutoff v zero c d) two (GaussianGammaHalfIntegerDomain.radius zero) d hd
    exact le_trans (le_add_left C one) (le_congr endpoint.eqSymm (.eqRefl _) (le_refl _))
  have query : Γ ⊢[PRAAx] le (p+T) q := by
    change Γ ⊢[PRAAx] le (p+T) (succ v+T+num 6)
    ipra_le! with [p_le_v]
  have hp : Γ ⊢[PRAAx] le (TerminalSchurGaussianGridClock.precision D t) p := le_add_right _ _
  have htp : Γ ⊢[PRAAx] le t p :=
    le_trans (le_add_right _ _) (le_trans (le_add_left _ _) hp)
  have grid : Γ ⊢[PRAAx] le (err*unit t) K :=
    TerminalSchurGaussianGridClock.paid D t p q C E T hp later span query
  have hE : Γ ⊢[PRAAx] le one E := unit_positive _
  have hpw : Γ ⊢[PRAAx] pw one D ≐ one := by ipra_pow_eq
  have hK : Γ ⊢[PRAAx] le one K :=
    Common.one_le_mul _ _ (unit_positive q) (le_congr hpw (.eqRefl _) (pw_le_pw D hE))
  have bound := TerminalSchurGaussianSignedJetObservation.observed f A B H J t p x xπ hH rows
  exact final_radius _ (pw H J) k (combine_errors _ (pw H J) t p K err hK htp grid bound)

#print axioms observed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedJetCofinal
