import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotBox

/-!
# The finite pole test from an off-axis test on the continued germ

## What the finite pole contradiction uses

`FinitePolePilotBox.witness_contradiction` (and through it `ActualLaplacePole`, `NodeJoinPole`,
`NodeJoinTop`, `ScalarElevenTop`) consumes exactly one analytic datum of the pole test, the
lower bound `witness`

  `|X| ≥ 2(B+1)+1`,   `X = Σ_{i<N} c_i · w_i · E_J(a_i)`,

where `N` is the window of the last stage, `w_i` and `a_i` its weights and Taylor arguments read
at the stage datum `x`, `E_J(a) = Σ_{k<J} a^k/k!` the truncated exponential of the Taylor order
`J = d+1` (so `X` is a value at displacement one of the normalised leftward coordinate), and
`c_i` the phases with `|c_i| ≤ 1` (hypothesis `hc`). The same hypotheses give
`|X| ≤ 2(B+1)` by positivity (`FinitePolePilotBox.transform_bound`), so `witness` can only be
the end of a refutation.

Writing `c_i w_i` as one complex weight, `X` is the positive window with rotated weights at
displacement one (`phase_sum_eq`):

  `X = shiftedPrefix (phasedWeight phase weight) argument N J x`.

With `c_i = e^{iτ a_i}` (rounded to a Gaussian rational of norm at most one) this is the finite
transform `Σ w_i e^{a_i ζ}` of the window, truncated at the order `J`, at the point
`ζ = 1 + iτ`: the window seen from the off-axis center at height `τ` above the stage-`T`
center. The phases are therefore the ordinate of the test, and they stay a free program.

## Why the test cannot live in the stage-`T` disk

The germ `C = G(T,·)` of the last stage has the cap `|C| ≤ B` on the disk of radius four
(hypothesis `germ` of the top theorems). A point `z` of that disk where `|C(z)| > B` contradicts
the cap at once (`final_disk_test_refuted`). Hence an off-axis test must be read on a germ `Q`
of the continued transform `Ψ` at a center off the real axis, outside the stage-`T` disk, which
is not covered by the cap `B`.

## The off-axis test

`germTest phase weight argument N J x Q z B` asserts, for a polynomial `Q` (the germ of the
continued transform `Ψ` about the off-axis center) and a point `z` of its chart:

1. `|Q(z)| ≥ 2(B+1)+3`: the continued transform is large there (it has a pole nearby, which is
   where a zero off the critical line enters);
2. `|X^τ - Q(z)| ≤ 1`, where `X^τ = shiftedPrefix (phasedWeight phase weight) argument N J x` is
   the rotated window at displacement one: the finite window agrees with the germ at that point.

Proved here, for arbitrary terms in an arbitrary context:

* `phase_sum_eq`: the phase-modulated quadrature of the pilot is the positive quadrature with the
  rotated weights `c_i w_i`.
* `lower_of_near`: if `|Q| ≥ A`, `|X - Q| ≤ E` and `E + C < A`, then `|X| ≥ C` (by the totality of
  the rational order and the triangle inequality; no square root is taken).
* `witness_of_germ_test`: `germTest` gives the finite pole test `witness` of the pilot.
* `germ_test_contradiction`: under the hypotheses of the finite continuation step
  (`FinitePolePilotBox.witness_contradiction`), `germTest` derives every formula.
* `final_disk_test_refuted`: a lower bound `A > B` for the stage-`T` germ at a point of its disk
  of radius four derives every formula.

Not proved here: `germTest` itself. Both of its clauses are open analytic inputs: (1) is what the
L-function side must supply from a zero off the critical line (a lower bound of the continued
germ near the corresponding pole), and (2) is the agreement of the rotated window with that germ
at the test point, which a vertical chain of disks from the stage-`T` disk to the off-axis
center must supply (via the two-radius estimate `FinitePolePilotChain.shifted_disk_at`, with the
half-plane bound `|X^τ| ≤ 2(B+1)` of positivity, `FinitePolePilotBox.phase_cap`, as the outer
cap of the window). The phases `phase` and their bound `hc` remain inputs as well.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OffAxisTest

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric norm_from_distance_same)
open GaussianRationalFiniteSum (sum termsEqual)
open GaussianRationalHorner (evaluate qmul subst_qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open FinitePolePilotBox (phaseBody phaseBounds phase_at bound_against_witness witness_contradiction)
open FinitePolePilotChain (diskCap disk_cap_at)
open FinitePolePilotDisk (innerAgreement)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPositiveLaplaceMoments (shiftedBody shiftedPrefix shifted_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The phase-modulated quadrature as a quadrature with rotated weights -/

/-- The rotated weight `c_i w_i` of the node `var 0` at the datum `var 1`. -/
def phasedWeight (phase weight : PTm 2) : PTm 2 := qmul phase weight

theorem phased_weight_at (phase weight : PTm 2) (i x : PTm n) :
    inst2 (phasedWeight phase weight) i x = qmul (inst2 phase i x) (inst2 weight i x) := by
  simp only [phasedWeight,inst2,subst_qmul]

/-- One node of the phase-modulated quadrature is the node of the rotated quadrature. -/
theorem phase_entry (phase weight argument : PTm 2) (i J x : PTm n) :
    Γ ⊢[PRAAx] inst2 (phaseBody phase weight argument) i (pairT J x) ≐
      inst2 (shiftedBody (phasedWeight phase weight) argument) i (pairT J x) := by
  have rotated := shifted_entry (Γ := Γ) (phasedWeight phase weight) argument i J x
  rw [phased_weight_at] at rotated
  exact (phase_at phase weight argument i J x).eqTrans
    ((qmul_congr (.eqRefl _) (shifted_entry weight argument i J x)).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans rotated.eqSymm))

/-- **The phase-modulated quadrature is the positive quadrature with rotated weights.** -/
theorem phase_sum_eq (phase weight argument : PTm 2) (N J x : PTm n) :
    Γ ⊢[PRAAx] sum (phaseBody phase weight argument) N (pairT J x) ≐
      shiftedPrefix (phasedWeight phase weight) argument N J x := by
  unfold shiftedPrefix
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  refine .allI (.impI ?_)
  simpa only [Syn.shift,subst_pairT] using
    phase_entry (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) phase weight argument (var 0)
      (Syn.shift J) (Syn.shift x)

/-! ### A lower bound from a nearby large value -/

/-- **Reverse triangle inequality for certified lower bounds.** If `|Q| ≥ A`, `|X - Q| ≤ E` and
`E + C < A`, then `|X| ≥ C`. -/
theorem lower_of_near (X Q A E C : PTm n) (big : Γ ⊢[PRAAx] lower Q A one)
    (near : Γ ⊢[PRAAx] distanceBounded X Q E one) (gap : Γ ⊢[PRAAx] lt (E+C) A) :
    Γ ⊢[PRAAx] lower X C one := by
  refine .orE (RationalArgmin.total (GaussianRationalMetric.qnormSq X)
    (GaussianRationalMetric.squaredTolerance C one)) ?_ Prf.hyp0
  have small : (GaussianRationalMetric.bounded X C one :: Γ) ⊢[PRAAx] bounded X C one := Prf.hyp0
  have hQ : (GaussianRationalMetric.bounded X C one :: Γ) ⊢[PRAAx] bounded Q (E+C) one :=
    norm_from_distance_same (le_refl one) (distance_symmetric X Q E one (le_refl one) near.wk) small
  exact bound_against_witness Q (E+C) A _ hQ big.wk gap.wk

/-! ### The off-axis test -/

/-- The level of the off-axis test: three above the positivity bound `2(B+1)`. -/
def testLevel (B : PTm n) : PTm n := succ (succ (succ (two*(B+one))))

/-- **The off-axis test on the continued germ.** The germ `Q` of the continued transform about an
off-axis center has norm at least `2(B+1)+3` at the point `z` of its chart, and the window with
the rotated weights `c_i w_i`, at displacement one, agrees with `Q(z)` within one. -/
def germTest (phase weight argument : PTm 2) (N J x Q z B : PTm n) : Fm PTm n :=
  lower (evaluate Q z) (testLevel B) one ⋏
    distanceBounded (shiftedPrefix (phasedWeight phase weight) argument N J x) (evaluate Q z) one one

/-- **The finite pole test from the off-axis test.** -/
theorem witness_of_germ_test (phase weight argument : PTm 2) (N J x Q z B : PTm n)
    (test : Γ ⊢[PRAAx] germTest phase weight argument N J x Q z B) :
    Γ ⊢[PRAAx] lower (sum (phaseBody phase weight argument) N (pairT J x)) (succ (two*(B+one))) one := by
  have near : Γ ⊢[PRAAx] distanceBounded (sum (phaseBody phase weight argument) N (pairT J x))
      (evaluate Q z) one one :=
    distance_congr (phase_sum_eq phase weight argument N J x).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      test.andE₂
  have gap : Γ ⊢[PRAAx] le (succ (one+succ (two*(B+one)))) (testLevel B) := by
    unfold testLevel
    exact le_congr (.eqRefl _) (by ipra_ring) (le_refl (succ (one+succ (two*(B+one)))))
  exact lower_of_near _ (evaluate Q z) (testLevel B) one (succ (two*(B+one))) test.andE₁ near gap

/-- **The off-axis test is refuted by the finite continuation step.** Under the hypotheses of
`FinitePolePilotBox.witness_contradiction` (positivity of the long window, the germ cap `B` on
the disk of radius four, the agreement of the long window with the germ on the inner disk,
`4(d+1) ≤ p`, phases of norm at most one), `germTest` at the short window derives every formula. -/
theorem germ_test_contradiction (phase weight argument : PTm 2) (M K d x C B p Q z : PTm n) (φ : Fm PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (M+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (M+K) x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer weight argument d (M+K) x) C p)
    (hpay : Γ ⊢[PRAAx] le (num 4*succ d) p)
    (hc : Γ ⊢[PRAAx] phaseBounds phase M x)
    (test : Γ ⊢[PRAAx] germTest phase weight argument M (succ d) x Q z B) :
    Γ ⊢[PRAAx] φ :=
  witness_contradiction phase weight argument M K d x C B p φ hw ha hC hcan germ initial hpay hc
    (witness_of_germ_test phase weight argument M (succ d) x Q z B test)

/-- **A test inside the stage-`T` disk is refuted by the germ cap.** If `|C| ≤ B` on the disk of
radius four, a point `z` of that disk with `|C(z)| ≥ A > B` derives every formula; so the large
value of a pole test cannot be read on the germ of the last stage. -/
theorem final_disk_test_refuted (C z A B : PTm n) (φ : Fm PTm n)
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one) (hz : Γ ⊢[PRAAx] bounded z (num 4) one)
    (big : Γ ⊢[PRAAx] lower (evaluate C z) A one) (gap : Γ ⊢[PRAAx] lt B A) : Γ ⊢[PRAAx] φ :=
  bound_against_witness _ B A φ (disk_cap_at C (num 4) one B one z germ hz) big gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OffAxisTest
