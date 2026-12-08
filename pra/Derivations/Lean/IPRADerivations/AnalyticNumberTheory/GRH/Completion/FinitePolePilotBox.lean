import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotDisk
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-!
# The finite transform bound with arbitrary phases, and a certified witness against it

This module proves the finite contradiction that a pole test has to invoke. It does not contain
a pole test: no box, boundary separation, zero count or winding contribution of an evaluator,
and no source identity occur here.

* `phase_cap`: for a positive finite Laplace quadrature whose shifted prefix of Taylor order `J`
  over the first `M` nodes is at most `W`, and for an arbitrary program of complex phases of norm
  at most one, the phase-modulated quadrature `∑_{i<M} c_i w_i E_J(a_i)` has norm at most `W`.
  This is the finite form of the bound of the transform on a whole half-plane: the phases stand
  for the factors `e^{-i τ v}` at an arbitrary ordinate `τ`.
* `transform_bound`: with the hypotheses of the continuation step (positivity, germ cap `B` on
  the disk of radius four, agreement `2^-p` of the long window with the germ on the inner disk,
  `4(d+1) ≤ p`), the phase-modulated quadrature of the short window is at most `2(B+1)`.
* `witness_contradiction`: under the same hypotheses, a certified lower bound `2(B+1)+1` for the
  norm of one phase-modulated quadrature of the short window derives every formula.

What a pole test must add is the production of such a witness from a certified bad box: the
finite transform identity that expresses the modulated quadrature through the regularized
evaluator near the box, with every error below the certified contribution.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotBox

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialTermBound (positive_prefix)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds sum_bound)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply positiveTerms)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (canonical qmul qmul_canonical subst_qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded comparison_to_cleared squared_tolerance_represents)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement germ_circle initial_circle)
open FinitePolePilotNode (explicit_radius)
open FinitePolePilotTail (positive_terms_mono)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients caps_from_disk_comparisons)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPositiveLaplaceCauchyPayment (shifted_prefix_cap_from_cauchy)
open PrimeRemainderPositiveLaplaceMoments (shiftedBody shiftedPrefix shifted_entry)
open PrimeRemainderPositiveLaplaceTail (positive_self_radius)
open RationalArgmin (rationalLE transitive)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The node contribution of the shifted quadrature times the phase of the node. The packed data
is `(J, x)`; the phase program is read at the node `var 0` and the datum `x`. -/
def phaseBody (phase weight argument : PTm 2) : PTm 2 :=
  qmul (inst2 phase (var 0) (sndT (var 1))) (shiftedBody weight argument)

theorem phase_at (phase weight argument : PTm 2) (i J x : PTm n) :
    Γ ⊢[PRAAx] inst2 (phaseBody phase weight argument) i (pairT J x) ≐
      qmul (inst2 phase i x) (inst2 (shiftedBody weight argument) i (pairT J x)) := by
  have e : inst2 (phaseBody phase weight argument) i (pairT J x) =
      qmul (inst2 phase i (sndT (pairT J x))) (inst2 (shiftedBody weight argument) i (pairT J x)) := by
    simp only [inst2,phaseBody,subst_qmul,Syn.subst_subst]
    refine congrArg₂ qmul (congrArg (fun f => Syn.subst f phase) ?_) rfl
    funext j
    fin_cases j <;> simp
  rw [e]
  exact qmul_congr (congrInst2 phase (.eqRefl _) (snd_pair _ _)) (.eqRefl _)

/-- Every phase of the first `M` nodes has norm at most one. -/
def phaseBounds (phase : PTm 2) (M x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶ bounded (inst2 phase (var 0) (Syn.shift x)) one one)

private theorem times_unit (z c : PTm n) (hz : Γ ⊢[PRAAx] bounded z one one) (hc : Γ ⊢[PRAAx] boundBy c c) :
    Γ ⊢[PRAAx] boundBy (qmul z c) c := by
  let A := GaussianPositiveRealArithmetic.numerator (fstT c)
  let D := denominatorOf (fstT c)
  have hD := RationalArgmin.denominator_positive (Γ := Γ) (fstT c)
  exact .andI hc.andE₁ (bound_congr (.eqRefl _) (one_mul A) (one_mul D)
    (bounded_product z c one one A D (le_refl one) hD hz hc.andE₂))

private theorem phase_row (phase weight argument : PTm 2) (i J x : PTm n)
    (hwi : Γ ⊢[PRAAx] positive (inst2 weight i x)) (hai : Γ ⊢[PRAAx] positive (inst2 argument i x))
    (hci : Γ ⊢[PRAAx] bounded (inst2 phase i x) one one) :
    Γ ⊢[PRAAx] boundBy (inst2 (phaseBody phase weight argument) i (pairT J x))
      (inst2 (shiftedBody weight argument) i (pairT J x)) := by
  let term := inst2 (shiftedBody weight argument) i (pairT J x)
  have read := shifted_entry (Γ := Γ) weight argument i J x
  have pos : Γ ⊢[PRAAx] positive term :=
    positive_congr read.eqSymm (positive_multiply _ _ hwi (positive_prefix _ J hai))
  have can : Γ ⊢[PRAAx] canonical term := GaussianRationalHorner.canonical_congr read (qmul_canonical _ _)
  exact GaussianPositiveRadiusFiniteSum.bound_congr (phase_at phase weight argument i J x).eqSymm (.eqRefl _)
    (times_unit _ term hci (positive_self_radius term pos can))

/-- The phase-modulated quadrature is dominated by the positive one. -/
theorem phase_cap (phase weight argument : PTm 2) (M J x W : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight M x) (ha : Γ ⊢[PRAAx] positiveTerms argument M x)
    (hc : Γ ⊢[PRAAx] phaseBounds phase M x)
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix weight argument M J x)) (fstT (radiusPoint W one))) :
    Γ ⊢[PRAAx] bounded (sum (phaseBody phase weight argument) M (pairT J x)) W one := by
  have rows : Γ ⊢[PRAAx] rowBounds (phaseBody phase weight argument) (shiftedBody weight argument) M
      (pairT J x) (pairT J x) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift M) := Prf.hyp0
    have row := phase_row phase weight argument (var 0) (Syn.shift J) (Syn.shift x)
      (hw.allOpen.wk.impE hi) (ha.allOpen.wk.impE hi) (hc.allOpen.wk.impE hi)
    simpa only [Δ,Syn.shift,subst_pairT] using row
  exact explicit_radius _ _ W one (sum_bound _ _ M _ _ rows) (le_refl one) cap

/-- The finite transform bound of the continuation step, at arbitrary phases: the short window
is at most `2(B+1)`. -/
theorem transform_bound (phase weight argument : PTm 2) (M K d x C B p : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (M+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (M+K) x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer weight argument d (M+K) x) C p)
    (hpay : Γ ⊢[PRAAx] le (num 4*succ d) p)
    (hc : Γ ⊢[PRAAx] phaseBounds phase M x) :
    Γ ⊢[PRAAx] bounded (sum (phaseBody phase weight argument) M (pairT (succ d) x)) (two*(B+one)) one := by
  have hMN : Γ ⊢[PRAAx] le M (M+K) := le_add_right M K
  have caps := caps_from_disk_comparisons weight argument (M+K) (succ d) x C d B p (le_refl _) hC hcan hw ha
    (germ_circle C B germ) (initial_circle _ C p initial)
  have capM := shifted_prefix_cap_from_cauchy weight argument M (M+K) (succ d) x B p hMN hw ha hpay caps
  exact phase_cap phase weight argument M (succ d) x (two*(B+one))
    (positive_terms_mono weight M (M+K) x hMN hw) (positive_terms_mono argument M (M+K) x hMN ha) hc capM

/-- A norm bound `A` and a certified lower bound `C > A` for the same value are contradictory. -/
theorem bound_against_witness (q A C : PTm n) (φ : Fm PTm n) (hb : Γ ⊢[PRAAx] bounded q A one)
    (hl : Γ ⊢[PRAAx] lower q C one) (hAC : Γ ⊢[PRAAx] lt A C) : Γ ⊢[PRAAx] φ := by
  have order : Γ ⊢[PRAAx] rationalLE (GaussianRationalMetric.squaredTolerance C one)
      (GaussianRationalMetric.squaredTolerance A one) := transitive hl hb
  have cleared := comparison_to_cleared _ _ (C*C) (A*A) (one*one) (one*one)
    (squared_tolerance_represents C one (le_refl one)) (squared_tolerance_represents A one (le_refl one)) order
  have small : Γ ⊢[PRAAx] le (C*C) (A*A) := le_congr (by ipra_ring) (by ipra_ring) cleared
  have square : Γ ⊢[PRAAx] le (succ A*succ A) (C*C) :=
    le_trans (mul_le_mul_right (succ A) hAC) (mul_le_mul_left C hAC)
  have strict : Γ ⊢[PRAAx] lt (A*A) (C*C) :=
    le_trans (le_of_eq_add (d := A+A) (by ipra_ring)) square
  exact le_lt_absurd φ small strict

/-- The finite contradiction of the pole test. Under the hypotheses of the continuation step, a
certified lower bound `2(B+1)+1` for the norm of a phase-modulated quadrature of the short
window derives every formula `φ`. -/
theorem witness_contradiction (phase weight argument : PTm 2) (M K d x C B p : PTm n) (φ : Fm PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (M+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (M+K) x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer weight argument d (M+K) x) C p)
    (hpay : Γ ⊢[PRAAx] le (num 4*succ d) p)
    (hc : Γ ⊢[PRAAx] phaseBounds phase M x)
    (witness : Γ ⊢[PRAAx] lower (sum (phaseBody phase weight argument) M (pairT (succ d) x))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ :=
  bound_against_witness _ (two*(B+one)) (succ (two*(B+one))) φ
    (transform_bound phase weight argument M K d x C B p hw ha hC hcan germ initial hpay hc) witness (le_refl _)

#print axioms transform_bound
#print axioms witness_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotBox
