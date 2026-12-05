import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerDyadicRows
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerCutoffClock
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianDyadicHyperbolaTail
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation

/-! The literal finite Euler sum reads as the Dirichlet logarithmic
quotient with an explicit numerator error and a paid denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerProduct

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower inverse_bound)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_congr_bounded sum_canonical)
open GaussianRootSchedule (binaryLength)
open RetainedPrimePowerEulerLine (source)
open RetainedVaryingEulerCutoff (data subst_data dirichletBody dirichlet_body_at eulerBody rowBudget)
open RetainedVaryingEulerCutoffClock (cutoffClock hyperbolic_at_cutoff_clock)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RawCharacterFractionalLogWeight (stride)
open ChangedLevelPrimePrefix (prefixData subst_prefixData source_row)
open RawCharacterPrunedSampling (shortPrefix)
open GaussianDyadicHyperbolaTail (thresholdAt rectangular_at_hyperbola_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threshold (b E : PTm n) : PTm n :=
  thresholdAt (stride one b) (stride one b*num 17) (stride one b*num 17) E

def eulerHead (q o c l K p a b u v den X : PTm n) : PTm n :=
  sum (shiftBody eulerBody) X (data q o c l K p a b u v den)

def dirichletHead (q o c l K p a b u v den X : PTm n) : PTm n :=
  sum (shiftBody dirichletBody) X (data q o c l K p a b u v den)

def logarithmicHead (q o c l K p a b u v den X : PTm n) : PTm n :=
  sum RawCharacterFractionalLogWeight.body X (RawCharacterFractionalLogWeight.data q o c K p l a b u v den one)

/-- The unweighted factor of the actual rectangular product is exactly
the original finite raw observation, on the same cutoff and clocks. -/
theorem dirichlet_head_readback (q o c l K p a b u v den X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] dirichletHead q o c l K p a b u v den X ≐ shortPrefix X q o c K p a b u v den := by
  change Γ ⊢[PRAAx] sum (shiftBody dirichletBody) X (data q o c l K p a b u v den) ≐
    sum CorrectedCharacterWeightedTail.body X (prefixData q o c K p a b u v den)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
  simp only [Syn.shift,subst_data,subst_prefixData]
  rw [inst2_shiftBody]
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  exact (dirichlet_body_at (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b)
    (sh u) (sh v) (sh den) (succ i)).eqTrans
    (source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
      i (Common.pos_of_one_le hq')).eqSymm

def errorNumerator (X l p E : PTm n) : PTm n :=
  two*(unit p*unit l)+(X*rowBudget X (binaryLength X) l p)*E

def errorDenominator (l p E : PTm n) : PTm n := E*(unit p*unit l)

/-- At a finite cutoff the original Euler and Dirichlet product
approximates the original order-one log-weighted head. -/
theorem rectangular_near_log_head (q o c l floor p a b u v den X E : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) (hE : Γ ⊢[PRAAx] le one E)
    (hX : Γ ⊢[PRAAx] le (threshold b E) X) :
    let K := cutoffClock X floor p a b u v den
    Γ ⊢[PRAAx] distanceBounded
      (qmul (eulerHead q o c l K p a b u v den X) (dirichletHead q o c l K p a b u v den X))
      (logarithmicHead q o c l K p a b u v den X) (errorNumerator X l p E) (errorDenominator l p E) := by
  let K := cutoffClock X floor p a b u v den
  let x := data q o c l K p a b u v den
  let R := stride one b
  let A := R*num 17
  have hR : Γ ⊢[PRAAx] le one R := positive_product _ _ Common.one_le_two hb
  have rowE := RetainedVaryingEulerDyadicRows.dyadic_rows true q o c l K p a b u v den hs hb ha
  have rowD := RetainedVaryingEulerDyadicRows.dyadic_rows false q o c l K p a b u v den hs hb ha
  have rectangle := rectangular_at_hyperbola_at eulerBody dirichletBody X x R A A E hR rowE rowD hE hX
  have hyperbola := hyperbolic_at_cutoff_clock q o c l floor p a b u v den X hs hb hc
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hE
    (positive_product _ _ (unit_positive p) (unit_positive l)) rectangle hyperbola

/-- Cancel the actual raw Dirichlet head when its magnitude is at least
1/D. The positive prime-power sum then reads the negative logarithmic
derivative quotient, at the same finite cutoff and clocks. -/
theorem euler_near_quotient (q o c l floor p a b u v den X E D : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) (hE : Γ ⊢[PRAAx] le one E)
    (hX : Γ ⊢[PRAAx] le (threshold b E) X) (hD : Γ ⊢[PRAAx] le one D)
    (hRaw : Γ ⊢[PRAAx] lower (shortPrefix X q o c (cutoffClock X floor p a b u v den) p a b u v den) one D) :
    let K := cutoffClock X floor p a b u v den
    Γ ⊢[PRAAx] distanceBounded (eulerHead q o c l K p a b u v den X)
      (quotient (logarithmicHead q o c l K p a b u v den X) (dirichletHead q o c l K p a b u v den X))
      (D*errorNumerator X l p E) (errorDenominator l p E) := by
  let K := cutoffClock X floor p a b u v den
  let P := eulerHead q o c l K p a b u v den X
  let L := dirichletHead q o c l K p a b u v den X
  let T := logarithmicHead q o c l K p a b u v den X
  have hL : Γ ⊢[PRAAx] lower L one D :=
    GaussianRationalLowerBounds.lower_congr (dirichlet_head_readback q o c l K p a b u v den X hs.andE₁).eqSymm
      (.eqRefl _) (.eqRefl _) hRaw
  have cap := inverse_bound L one D (le_refl _) hD hL
  have identity := reciprocal_identity_of_lower L one D (le_refl _) hD hL
  have hE' : Γ ⊢[PRAAx] le one (errorDenominator l p E) :=
    positive_product _ _ hE (positive_product _ _ (unit_positive p) (unit_positive l))
  have left : Γ ⊢[PRAAx] qmul (reciprocal L) (qmul P L) ≐ P :=
    (qmul_commutative _ _).eqTrans ((qmul_associative _ _ _).eqTrans
      ((qmul_congr (.eqRefl P) identity).eqTrans (qmul_one_right _ (sum_canonical _ _ _))))
  exact distance_congr left (qmul_commutative (reciprocal L) T)
    (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hE' cap (rectangular_near_log_head q o c l floor p a b u v den X E hs hb ha hc hE hX))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerProduct
