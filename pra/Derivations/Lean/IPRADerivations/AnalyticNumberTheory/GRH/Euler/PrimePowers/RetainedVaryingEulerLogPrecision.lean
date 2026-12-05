import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerCutoffClock

/-! Explicit primitive recursive cutoff and sample clocks for the
cofinal comparison of all orders of the literal sampled Euler product. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open ChangedLevelPrimeFactor (sampleCost)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRootSchedule (binaryLength binary_length_correct)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedPrimePowerEulerLine (source)
open RetainedVaryingEulerCoefficient (splitLogError logError)
open RetainedVaryingEulerCutoff (rowBudget data)
open RetainedVaryingEulerCutoffClock (cutoffClock cutoff_clock_valid)
open RetainedVaryingEulerLogCutoff (cutoffData)
open RetainedVaryingEulerLogOrderSum (hyperbolaOrderBody)
open RetainedVaryingEulerLogHead (momentBudget hyperbolas_near_log_head)
open RetainedVaryingEulerLogProduct (rectangularOrderBody commonThreshold rectangular_orders_near_hyperbolas)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowCost (X B k : PTm n) : PTm n :=
  X*(succ X*splitLogError B k+pw B k*(succ X*(B*sampleCost)+logError X))

def precision (X k E : PTm n) : PTm n :=
  num 7+binaryLength ((two*E)*rowCost X (binaryLength X) k)

def rectangularRadius (k : PTm n) : PTm n := succ k*(unit k*two)

def rectangularClock (k E : PTm n) : PTm n := (two*E)*rectangularRadius k

def minimumCutoff (b k E : PTm n) : PTm n := commonThreshold b k (rectangularClock k E)

private theorem row_clock_pays (X k E : PTm n) :
    let B := binaryLength X
    let p := precision X k E
    let U := unit p
    Γ ⊢[PRAAx] le ((X*momentBudget X B p p k)*(two*E)) (one*(U*(U*U))) := by
  intro B p U
  let C := rowCost X B k
  have length : Γ ⊢[PRAAx] le (binaryLength ((two*E)*C)) p := le_add_left _ _
  have cap := le_trans (binary_length_correct ((two*E)*C)).andE₁ (unit_monotone length)
  have numerator : Γ ⊢[PRAAx] (X*momentBudget X B p p k)*(two*E) ≐ ((two*E)*C)*(U*U) := by
    dsimp only [momentBudget,rowBudget,C,rowCost,U]
    ipra_ring
  exact le_congr numerator.eqSymm (one_mul _).eqSymm (mul_le_mul_right (U*U) cap)

/-- At each later cutoff use a single original phase and logarithm clock,
and pay the two finite comparisons in the same requested precision. -/
theorem comparison_at_explicit_clocks (q o a b u v den floor X k E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hd : Γ ⊢[PRAAx] le one den)
    (hE : Γ ⊢[PRAAx] le one E) (hX : Γ ⊢[PRAAx] le (minimumCutoff b k E) X) :
    let p := precision X k E
    let c := p+num 552
    let K := cutoffClock X floor p a b u v den
    let z := pairT X (cutoffData p k (data q o c p K p a b u v den))
    let w := RawCharacterFractionalLogWeight.data q o c K p p a b u v den (succ k)
    Γ ⊢[PRAAx] distanceBounded (sum rectangularOrderBody (succ k) z)
      (sum RawCharacterFractionalLogWeight.body X w) one E := by
  intro p c K z w
  let B := binaryLength X
  let U := unit p
  let D := U*(U*U)
  let T := two*E
  let R := rectangularRadius k
  let V := rectangularClock k E
  let rect := sum rectangularOrderBody (succ k) z
  let hyper := sum hyperbolaOrderBody (succ k) z
  let log := sum RawCharacterFractionalLogWeight.body X w
  have hp : Γ ⊢[PRAAx] le (num 7) p := le_add_right _ _
  have hc : Γ ⊢[PRAAx] le (num 552) c := le_add_left _ _
  have phase : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c :=
    add_le_add_left p (le_of_eq_add (d := num 26) (by ipra_ring))
  have src : Γ ⊢[PRAAx] source q o c p den := .andI hq (.andI ho (.andI hc (.andI hp hd)))
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (unit_positive p)
    (positive_product _ _ (unit_positive p) (unit_positive p))
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ Common.one_le_two hE
  have hR : Γ ⊢[PRAAx] le one R := positive_product _ _ (Common.one_le_succ k)
    (positive_product _ _ (unit_positive k) Common.one_le_two)
  have hV : Γ ⊢[PRAAx] le one V := positive_product _ _ hT hR
  have first : Γ ⊢[PRAAx] distanceBounded rect hyper R V :=
    rectangular_orders_near_hyperbolas q o c p K p a b u v den X k V src hb ha hV hX
  have second : Γ ⊢[PRAAx] distanceBounded hyper log (X*momentBudget X B p p k) D :=
    hyperbolas_near_log_head q o c p K p a b u v den X B k src hb phase
      (cutoff_clock_valid X floor p a b u v den) (binary_length_correct X).andE₁
  have ratio : Γ ⊢[PRAAx] R*T ≐ one*V := by
    dsimp only [V,rectangularClock,R,T]
    ipra_ring
  have p1 : Γ ⊢[PRAAx] distanceBounded rect hyper one T :=
    distance_radius_mono _ _ _ _ _ _ hV hT (le_congr (.eqRefl _) ratio (le_refl _)) first
  have p2 : Γ ⊢[PRAAx] distanceBounded hyper log one T :=
    distance_radius_mono _ _ _ _ _ _ hD hT (row_clock_pays X k E) second
  have sum : Γ ⊢[PRAAx] distanceBounded rect log (one+one) T :=
    distance_triangle_same _ _ _ _ _ _ hT p1 p2
  have total : Γ ⊢[PRAAx] (one+one)*E ≐ one*T := by
    dsimp only [T]
    ipra_ring
  exact distance_radius_mono _ _ _ _ _ _ hT hE (le_congr (.eqRefl _) total (le_refl _)) sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogPrecision
