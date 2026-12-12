import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOriginTailRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOriginFloor
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianGeometricSumBounds
import IPRADerivations.Analysis.Names.Arithmetic.GaussianBoundedInverseApartness

/-! The complete literal origin window has a positive norm. The
geometric fold is applied to the actual finite suffix after scaling it
by one ninth and then canceling that scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedInverseApartness (lower_under_half_error)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_represents radius_numerator_norm)
open GaussianExponentialReference (unit_monotone)
open GaussianGeometricSumBounds (decay sum_bound_on)
open GaussianRationalFiniteSum (sum sum_canonical multiplyBody)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalLowerBounds
  (lower lower_from_representation cancel_bounded_product reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product bound_congr qone reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qadd_sub_cancel)
open QSumTactics (qsum_shift_of_eq qsum_read_shift qsum_read_mul_left qsum_compile_mul_left)
open TerminalVacuumJacobiOrigin (normalizer original_row term)
open TerminalVacuumJacobiOriginFloor (head_pair_floor phaseClock)
open TerminalVacuumJacobiOriginSchedule (lateIndex lowerDenominator subst_lateIndex subst_lowerDenominator)
open TerminalVacuumJacobiOriginTailRows (geometric_tail_row)
open TerminalVacuumJacobiWindow (body data subst_data window)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def input (p q c d : PTm n) := data p q one c d (ZT.ofNat zero) (ZT.ofNat zero)

def suffix (p q c d L : PTm n) := sum (shiftBody body) L (input p q c d)

def tailClock (c d L : PTm n) := num 32*unit (lateIndex c d L)
def gaussianClock (c d L : PTm n) := tailClock c d L+num 8*lowerDenominator c d
def phaseFloor (n : ℕ) : PTm n := phaseClock n+num 552

ipra_subst input [ZT.subst_ofNat]
ipra_subst tailClock [unit,pw]

private theorem late_mono (c d i L : PTm n) (h : Γ ⊢[PRAAx] le i L) :
    Γ ⊢[PRAAx] le (tailClock c d i) (tailClock c d L) := by
  unfold tailClock lateIndex
  exact mul_le_mul_left (num 32) (unit_monotone
    (add_le_add_left _ (add_le_add_right two (mul_le_mul_left (num 4) h))))

private theorem lower_den_positive (c d : PTm n) :
    Γ ⊢[PRAAx] le one (lowerDenominator c d) :=
  GaussianFactorBudget.power_positive _ _ (by ipra_le!)

private theorem ninth_lower : Γ ⊢[PRAAx] lower (radiusPoint one (num 9 : PTm n)) one (num 9) := by
  have h9 : Γ ⊢[PRAAx] le one (num 9) := by ipra_le!
  exact lower_from_representation _ _ _ _ _ h9 h9 (radius_represents one (num 9) h9)
    (le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] num 9*num 9 ≐ num 9*num 9*(one*one)).eqTrans
        (congrMul (.eqRefl _) (radius_numerator_norm one).eqSymm))
      (le_refl _))

/-- The geometric sum pays the whole suffix of the literal finite
normalizing value, at its actual observation clocks. -/
theorem suffix_bound (p q c d L : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (scale : Γ ⊢[PRAAx] le (two*d) c) (pLate : Γ ⊢[PRAAx] le (num 552) p)
    (qLate : Γ ⊢[PRAAx] le (tailClock c d L) (unit q)) :
    Γ ⊢[PRAAx] bounded (suffix p q c d L) (num 72) (num 112*lowerDenominator c d) := by
  let t := shiftBody body
  let f := multiplyBody t
  let x := input p q c d
  let a : PTm n := radiusPoint one (num 9)
  let D := num 16*lowerDenominator c d
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ (by ipra_le!) (lower_den_positive c d)
  have h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶
      decay f (var 0) (Syn.shift (pairT a x)) (Syn.shift D)) := by
    ipra_enter [hi] with [hd,scale,pLate,qLate] using [a,x,D,subst_input,subst_lowerDenominator,subst_tailClock,unit,pw,
      GaussianDominantPairAlgebra.subst_radiusPoint]
    ipra_scope k sh Δ
    let A : PTm (n+1) := radiusPoint one (num 9)
    let D' := num 16*lowerDenominator (sh c) (sh d)
    let M := D'*pw (num 8) k
    let x' := input (sh p) (sh q) (sh c) (sh d)
    have r := geometric_tail_row (sh p) (sh q) (sh c) (sh d) k hd scale pLate
      (le_trans (late_mono (sh c) (sh d) k (sh L) (le_of_lt hi)) qLate)
    have read := qsum_read_mul_left (Γ := Δ) t A k x' (qsum_read_shift body k x' (.eqRefl (inst2 body (succ k) x')))
    have h9 : Δ ⊢[PRAAx] le one (num 9) := by ipra_le!
    have hM : Δ ⊢[PRAAx] le one M := Common.one_le_mul _ _
      (Common.one_le_mul _ _ (by ipra_le!) (lower_den_positive (sh c) (sh d)))
      (GaussianFactorBudget.power_positive _ _ (by ipra_le!))
    have scaled := bounded_product _ _ _ _ _ _ h9 hM (radius_bounded one (num 9) h9) r
    have fit : Δ ⊢[PRAAx] le ((one*num 9)*M) (one*(num 9*M)) := by
      exact le_congr (by ipra_ring) (one_mul _).eqSymm (le_refl (num 9*M))
    change Δ ⊢[PRAAx] bounded (inst2 f k (pairT A x')) one M
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ h9 hM) hM fit scaled)
  have folded := sum_bound_on f L (pairT a x) D hD h
  have read := qsum_compile_mul_left (Γ := Γ) a t L x (.eqRefl (suffix p q c d L))
  have bound := bound_congr (read.eqSymm.eqTrans (qmul_commutative a (suffix p q c d L))) (.eqRefl _) (.eqRefl _) folded
  have cancel := cancel_bounded_product (suffix p q c d L) a _ _ _ (sum_canonical _ _ _)
    (Common.one_le_mul _ _ (by ipra_le!) hD) (by ipra_le!) ninth_lower bound
  exact bound_congr (.eqRefl _) (by ipra_ring) (by unfold D; ipra_ring) cancel

/-- The native Jacobi normalizing window is bounded away from zero
at the original finite cutoff. The observation floors pay both its
leading pair and every row of the geometric suffix. -/
theorem nonzero_normalizer (p q c d L : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (scale : Γ ⊢[PRAAx] le (two*d) c)
    (pLate : Γ ⊢[PRAAx] le (phaseFloor n) p)
    (qLate : Γ ⊢[PRAAx] le (gaussianClock c d L) (unit q)) :
    Γ ⊢[PRAAx] lower (normalizer p q c d (succ L))
      (num 42) (two*(num 32*lowerDenominator c d)) := by
  let x := input p q c d
  let H := qadd (term p q c d zero) (term p q c d zero)
  let B := lowerDenominator c d
  let y := suffix p q c d L
  let z := normalizer p q c d (succ L)
  have hB := lower_den_positive (Γ := Γ) c d
  have phaseHead := le_trans (le_add_right (phaseClock n) (num 552)) pLate
  have phaseTail := le_trans (le_add_left (num 552) (phaseClock n)) pLate
  have gaussianHead := le_trans (le_add_left (num 8*B) (tailClock c d L)) qLate
  have gaussianTail := le_trans (le_add_right (tailClock c d L) (num 8*B)) qLate
  have head := head_pair_floor p q c d hd phaseHead gaussianHead
  have tail := suffix_bound p q c d L hd scale phaseTail gaussianTail
  have sum : Γ ⊢[PRAAx] z ≐ qadd H y :=
    (qsum_shift_of_eq body (x := x) (.eqRefl (succ L))).eqTrans
      (qadd_congr (original_row p q c d zero) (.eqRefl y))
  have read := (qsub_congr sum (.eqRefl H)).eqTrans (qadd_sub_cancel H y (sum_canonical _ _ _))
  have close : Γ ⊢[PRAAx] distanceBounded z H (num 72) (num 112*B) :=
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) tail
  have gap : Γ ⊢[PRAAx] le ((two*(num 32*B))*num 72) (num 42*(num 112*B)) := by
    ipra_le 96*Groth.ι (Q.mk Γ B)
  exact lower_under_half_error z H _ _ _ _ (Common.one_le_mul _ _ (by ipra_le!) hB)
    (Common.one_le_mul _ _ (by ipra_le!) hB) head close gap

/-- The literally scheduled normalizer can be canceled against its
canonical rational reciprocal. -/
theorem scheduled_reciprocal (p q c d L : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (scale : Γ ⊢[PRAAx] le (two*d) c)
    (pLate : Γ ⊢[PRAAx] le (phaseFloor n) p)
    (qLate : Γ ⊢[PRAAx] le (binaryLength (gaussianClock c d L)) q) :
    let z := normalizer p q c d (succ L)
    Γ ⊢[PRAAx] qmul z (reciprocal z) ≐ qone := by
  intro z
  have hB := lower_den_positive (Γ := Γ) c d
  have hD : Γ ⊢[PRAAx] le one (two*(num 32*lowerDenominator c d)) :=
    Common.one_le_mul two _ Common.one_le_two (Common.one_le_mul _ _ (by ipra_le!) hB)
  have budget := le_trans (binary_length_correct (Γ := Γ) (gaussianClock c d L)).andE₁ (unit_monotone qLate)
  exact reciprocal_identity_of_lower z _ _ (by ipra_le!) hD
    (nonzero_normalizer p q c d L hd scale pLate budget)

#print axioms suffix_bound
#print axioms nonzero_normalizer
#print axioms scheduled_reciprocal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizer
