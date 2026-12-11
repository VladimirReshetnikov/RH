import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedRightWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredRight

/-! The exact retained stored Mellin polynomials satisfy the right
product estimate at all vertices of the strip. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedRightProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_radius_mono_same distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open RectangularGridIndex (at_index index)
open TwistChoiceCount (gammaExponent)
open TwistChoiceSelection (parameters)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (rowError)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaGammaStripChart (radius factorHeight)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryRightGammaChart (phaseShift)
open TwistThetaOrdinaryRightGammaFactor (factorObservation)
open TwistThetaOrdinaryRightMeshPolynomial (polynomial_distance originPolynomialError)
open TwistThetaOrdinaryRightVertex (right_at_row)
open TwistThetaOrdinaryStoredRightProduct (polynomial_row_payments)
open TwistThetaOrdinaryUniformRight (uniformSchedule)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaRetainedRightWindow (right_grid)
open TwistThetaRetainedStoredRight (storedPolynomials indexed_mollifier_cap)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaStripGrid (origin denominator denominator_positive width height imaginaryNumerator)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem right_product_at_vertex (d Q o s t z Y C b y : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b) (hy : Γ ⊢[PRAAx] le y (height Y b))
    (phasePaid : Γ ⊢[PRAAx] le (num 32*rowError*t) (unit s)) :
    let J := uniformSchedule t z Y C
    let D := denominator b
    let B := imaginaryNumerator Y b y
    let point := GaussianSquareGrid.node (origin Y) D (width b) (index (width b) (width b) y)
    let P := storedPolynomials d Q o s t z Y C
    let G := factorObservation J.gammaPrecision Y D (thetaParity Q o) B
    (Γ ⊢[PRAAx] bounded (evaluate P.2 point) C one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (evaluate P.1 point) (evaluate P.2 point)) (qmul G G) (num 25) t ⋏
      lower G one (pw two (gammaExponent (factorHeight Y)))) := by
  intro J D B point P G cap
  let j := thetaParity Q o
  let x := data Q o s
  let K := meshFactor t (coefficientCutoff t)
  let R := J.detectorRefinement
  let V := J.timeDenominator
  let S := pred (K*R)
  let H := J.upperTime*V
  let r := J.rowClock
  let w := phaseShift D B
  let y₀ := gridData r w D V
  let u := centered (shifted w D) D
  let F := originGrid characterBody gridPhase (S+H) J.columns (succ d) V j r x z y₀
  let M := mollifierGrid mobiusCharacterBody gridPhase S H J.columns (succ d) V j r x z y₀
  let Fp := evaluate P.1 u
  let Mp := evaluate P.2 u
  let e := originPolynomialError J.upperTime V
  have hD := denominator_positive b hb
  ipra_rcases right_at_row Y b y hb hy as ⟨hB,read⟩
  ipra_rcases right_grid d Q o s t z Y C D B hQ ho hd odd ht hD hB phasePaid as
    ⟨hV,hCols,room,late,full,product,floor⟩
  ipra_rcases selected_amplitudes Q o s J.columns hQ ho as ⟨ampF,ampM⟩
  ipra_rcases polynomial_distance characterBody mobiusCharacterBody d t z Y D V K R S H J.upperTime J.columns
    j x r B hD hV hB hCols room (theta_parity_le_one Q o) ampF ampM as ⟨_,first,second⟩
  have fRead := evaluate_congr (.eqRefl P.1) read
  have mRead := evaluate_congr (.eqRefl P.2) read
  have mCap := bound_congr mRead.eqSymm (.eqRefl C) (.eqRefl one) cap
  have hu := unit_positive (Γ := Γ) r
  have compared := product_distance Fp F Mp M e (e+e) (unit r) C (num 4) hu
    (distance_symmetric _ _ _ _ hu first) (distance_symmetric _ _ _ _ hu second) mCap full
  have payments := polynomial_row_payments t z Y J.lowerTimeDenominator J.upperTime J.frozenPiClock C r late
  have budget : Γ ⊢[PRAAx] le ((C+num 8)*e*t) (unit r) := payments.andE₂.andE₂.andE₂
  have paid : Γ ⊢[PRAAx] le ((e*C+num 4*(e+e))*t) (one*unit r) :=
    le_congr (by ipra_ring) (one_mul _).eqSymm budget
  have near := distance_radius_mono _ _ _ _ _ _ hu ht paid compared
  have joined := distance_triangle_same _ _ _ _ _ _ ht near product
  have exactPoint := distance_congr (qmul_congr fRead mRead) (.eqRefl _) (.eqRefl _) (.eqRefl _) joined
  have enlarged := distance_radius_mono_same ht
    (show Γ ⊢[PRAAx] le (one+num 22) (num 25) by ipra_le!) exactPoint
  exact .andI enlarged floor

/-- The same unmarked catalogue that bounds the stored mollifier
certifies the right boundary without any separate norm input. -/
theorem right_product_of_unmarked (d Q o a g W s p₀ z Y b y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (Q*W))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (Q*W) g))
    (hb : Γ ⊢[PRAAx] le one b) (hy : Γ ⊢[PRAAx] le y (height Y b))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision Q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters Q a (selectorData Q g W s p₀ z)) ≐ zero)
    (phasePaid : Γ ⊢[PRAAx] le (num 32*rowError*pw (Q*W) g) (unit s)) :
    let t := pw (Q*W) g
    let C := (Q*W)*(Q*W)+num 3
    let J := uniformSchedule t z Y C
    let D := denominator b
    let B := imaginaryNumerator Y b y
    let point := GaussianSquareGrid.node (origin Y) D (width b) (index (width b) (width b) y)
    let P := storedPolynomials d Q o s t z Y C
    let G := factorObservation J.gammaPrecision Y D (thetaParity Q o) B
    Γ ⊢[PRAAx] distanceBounded (qmul (evaluate P.1 point) (evaluate P.2 point)) (qmul G G) (num 25) t ⋏
      lower G one (pw two (gammaExponent (factorHeight Y))) := by
  intro t C J D B point P G
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have address := at_index (width b) (height Y b) (width b) y (le_refl (Γ := Γ) _) hy
  have cap := indexed_mollifier_cap d Q o a g W s p₀ z Y b (index (width b) (width b) y)
    hQ ho hW size large hb address.andE₁ clock₀ off
  exact (right_product_at_vertex d Q o s t z Y C b y (Common.pos_of_one_le hQ) ho hd odd ht hb hy phasePaid) cap

#print axioms right_product_at_vertex
#print axioms right_product_of_unmarked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedRightProduct
