import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionProjectedPrimeSum

/-! A progression mass cap and the retained correction bounds put an
explicit cap on the principal logarithm. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionPrincipalBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (canonical qadd qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalSyntheticDivision (qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative)
open MetricTactics (distance_zero_of_bounded bounded_of_distance_zero bounded_difference_same)
open GeneratedExponentTables (count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterHalfTurnReadback (halfTurnClock)
open RawExponentTableProgram (totientT)
open RetainedCharacterColumnCancellation (columnPrecision)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryEulerPrimeProjection (negativeRealTwice project_zero)
open OrdinaryEulerPrimeCutoff (primeLinearSum)
open OrdinaryInvolutionPrimeSignSum (exactPrimeSum classPrimeSum exact_prime_class)
open OrdinaryInvolutionProjectedPrimeSum (project_distance principal_split retained_projection_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signBudget : PTm n :=
  let N := succ (count modulus)
  two*(N*two+(N*CharacterCyclicRootMultiplication.cyclicProductBudget+one))

def principalBudget (A R C : PTm n) := C+((signBudget+two*A)+count modulus*R)

private theorem exact_projection_bound (M L a b c t A : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (hM : Γ ⊢[PRAAx] le M (unit t))
    (hc : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) c)
    (ht : Γ ⊢[PRAAx] le (halfTurnClock (totientT modulus) t) c)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision modulus t)) c)
    (h : Γ ⊢[PRAAx] bounded (classPrimeSum M L a b) A one) :
    Γ ⊢[PRAAx] bounded (negativeRealTwice (exactPrimeSum M L a b c)) (signBudget+two*A) one := by
  let N : PTm n := succ (count modulus)
  let E := N*CharacterCyclicRootMultiplication.cyclicProductBudget+one
  let C := N*(M*two)+M*(one*E)
  have err := project_distance _ _ C (unit t) (unit_positive t) (exact_prime_class M L a b c t hb ha hc ht hp)
  have pay : Γ ⊢[PRAAx] le ((two*C)*one) (signBudget*unit t) := by
    exact le_congr (show Γ ⊢[PRAAx] (two*(N*two+E))*M ≐ (two*C)*one by dsimp only [C]; ipra_ring)
      (.eqRefl _) (mul_le_mul_left (two*(N*two+E)) hM)
  have near := distance_radius_mono _ _ _ _ _ _ (unit_positive t) (le_refl one) pay err
  have cap := distance_congr (.eqRefl _) project_zero (.eqRefl _) (.eqRefl _)
    (project_distance _ qzero A one (le_refl one) (distance_zero_of_bounded (le_refl one) h))
  exact bounded_of_distance_zero (le_refl one)
    (distance_triangle_same _ _ _ _ _ _ (le_refl one) near cap)

/-- The principal log is bounded by the class cap, orthogonality and
retiming errors, and the sum of retained correction caps. -/
theorem principal_log_bounded (M L a b c t w A R C : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (hM : Γ ⊢[PRAAx] le M (unit t))
    (hc : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) c)
    (ht : Γ ⊢[PRAAx] le (halfTurnClock (totientT modulus) t) c)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision modulus t)) c)
    (h : Γ ⊢[PRAAx] bounded (classPrimeSum M L a b) A one)
    (retained : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (count modulus)) ⟶
      bounded (primeLinearSum modulus (var 0) (Syn.shift c) (Syn.shift L) (Syn.shift a)
        (Syn.shift b) (Syn.shift M)) (Syn.shift R) (Syn.shift (one : PTm n))))
    (principal : Γ ⊢[PRAAx] bounded (qadd w (primeLinearSum modulus (count modulus) c L a b M)) C one)
    (hw : Γ ⊢[PRAAx] canonical w) :
    Γ ⊢[PRAAx] bounded w (principalBudget A R C) one := by
  let r := OrdinaryInvolutionProjectedPrimeSum.projectedRetainedSum M L a b c
  let p := primeLinearSum modulus (count modulus) c L a b M
  have point : Γ ⊢[PRAAx] canonical p := GaussianRationalFiniteSum.sum_canonical _ _ _
  have all := exact_projection_bound M L a b c t A hb ha hM hc ht hp h
  have read := bound_congr (principal_split M L a b c) (.eqRefl _) (.eqRefl _) all
  have every := retained_projection_bound M L a b c t R one (le_refl one) ht retained
  have bp := bound_congr (qadd_sub_cancel r p point) (.eqRefl _) (.eqRefl _)
    (bounded_difference_same (le_refl one) read every)
  have wp := bound_congr (qadd_commutative w p) (.eqRefl _) (.eqRefl _) principal
  exact bound_congr (qadd_sub_cancel p w hw) (.eqRefl _) (.eqRefl _)
    (bounded_difference_same (le_refl one) wp bp)

#print axioms principal_log_bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionPrincipalBound
