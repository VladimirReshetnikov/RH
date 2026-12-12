import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOriginApartUniform

/-! Transport the finite holomorphic comparison through the literal
division by the original nonvanishing CM Jacobi normalizer. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeNormalized

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianNameReciprocal (inverse_bound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product_one_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiGaugeCoordinates (radialCorrection phaseCorrection)
open TerminalVacuumJacobiGaugeSamples (gauge denominator_positive)
open TerminalVacuumJacobiGaugeWindow (rowBudget holomorphicWindow window_comparison)
open TerminalVacuumJacobiNormalizedLaw (scale value)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiOriginApartUniform (cap cap_positive apart_at)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumJacobiWindow (window)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gaugeCap : PTm n := two*pw (num 3) (num 8)

def holomorphicValue (p q g v N c e H K L : PTm n) (a b : ZT n) :=
  qmul (scale g v c e L) (holomorphicWindow p q N c e H K a b)

/-- A uniform cap for the fixed-band damping and unit phase. -/
theorem gauge_bound (p q N c e H : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] bounded (gauge p q N c e H a b) gaugeCap one := by
  let D := TerminalVacuumJacobiGaugeSamples.denominator N e
  let O := phaseOrder N
  let r := remainder (-phaseCorrection a b) O
  have hD := denominator_positive N e hN he
  have hO := order_positive N hN
  exact bounded_product_one_right (le_refl one) (observation_bound q (c*radialCorrection H b) D hD)
    (root_sample_bounded p O r hO (le_of_lt (remainder_range _ _ hO)))

/-- At the actual CM coefficient snapshot and an independently paid
origin, the finite normalized holomorphic series agrees with the
damped gauge of the original normalized observation. -/
theorem value_comparison (p q g v N d r H K L t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hq : Γ ⊢[PRAAx] le t q)
    (hg : Γ ⊢[PRAAx] le (phaseFloor n) g)
    (hv : Γ ⊢[PRAAx] le (gaussianClock (numerator d r) (denominator r) L) (unit v)) :
    let c := numerator d r
    let e := denominator r
    Γ ⊢[PRAAx] distanceBounded
      (qmul (gauge p q N c e H a b) (value p q g v N c e K L a b))
      (holomorphicValue p q g v N c e H K L a b) (cap d*(K*rowBudget)) (unit t) := by
  intro c e
  let R := cap d
  let Z := scale g v c e L
  let G := gauge p q N c e H a b
  let W := window p q N c e K a b
  have orig := apart_at d r g v L hd hg hv
  have inv := inverse_bound (normalizer g v c e (succ L)) R (cap_positive d) orig
  have compare := window_comparison p q N c e H K t a b hN (coefficient_range d r hd).andE₁ hp hq
  have transport : Γ ⊢[PRAAx] qmul Z (qmul G W) ≐ qmul G (qmul Z W) :=
    (qmul_associative Z G W).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative Z G) (.eqRefl W)).eqTrans (qmul_associative G Z W))
  exact distance_congr transport (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive t) inv compare)

#print axioms gauge_bound
#print axioms value_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeNormalized
