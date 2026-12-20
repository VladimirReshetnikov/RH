import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterName
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusLowerBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistClassSum
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisHead
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalEntryCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderVariableFiniteEulerName
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSumAxis
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianRealPolynomial

/-! A real approximation to a signed Euler observation at a positive real
argument. Use the literal nonnegative residue filter, keeping the signed
character column only in the error estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorResidue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ComplexQuarticVariation (weight weightedPhase)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (dyadic_rescale)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFiniteSumAxis (sum_axis)
open GaussianRationalHorner (ofGaussian_canonical qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderRealPolynomial (radius_axis)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open MellinTwistCoefficient (residueBody residue_at)
open PrimeRemainderCenterName (source)
open PrimeRemainderDirectTwistedColumn (twistCost signed_column_comparison)
open PrimeRemainderDirectTwistedFubini (parameters weightedBody weighted_at)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderRationalEntryCaps (observed_weight_cap)
open PrimeRemainderSignedLocalMean (meanFactor mean_factor_bound)
open PrimeRemainderVariableFiniteEuler (entryWeight observedMean weightBody weightData weight_at)
open GaussianRationalLowerBounds (reciprocal_radius)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open PrincipalRealAxisHead (phase_one real_weight)
open RationalGaussianEmbedding (axis axis_congr axis_multiply embed_axis)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mean_axis (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] axis (meanFactor q) := by
  have pos : Γ ⊢[PRAAx] le one (phi q) := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  exact axis_congr (reciprocal_radius pos (le_refl one)).eqSymm (radius_axis _ _ pos)

private theorem weight_axis (l K a b t : PTm n) : Γ ⊢[PRAAx] axis (entryWeight l K a b t) := by
  have eq : Γ ⊢[PRAAx] weightedPhase K zero a b zero zero one t ≐ weight K a b t :=
    (qmul_congr (.eqRefl _) (phase_one _ _ _ _ _ (le_refl _) (.eqRefl _))).eqTrans
      (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K)))
  have ratio := real_weight (Γ := Γ) K zero a b zero zero one t (le_refl _) (.eqRefl _)
  exact axis_multiply _ _ (axis_multiply _ _ (radius_axis _ one (le_refl _)) (embed_axis _))
    (axis_congr (ratio.eqSymm.eqTrans eq) (radius_axis _ _ (unit_positive K)))

def residue (q d c l K b m X : PTm n) : PTm n :=
  qmul (meanFactor q) (sum (residueBody weightBody) X (parameters q d c (weightData l K (b+m) b)))

theorem real (q d c l K b m X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] axis (residue q d c l K b m X) := by
  refine axis_multiply _ _ (mean_axis q hq) (sum_axis _ _ _ (.allI ?_))
  simp only [Syn.shift, PrimeRemainderDirectTwistedFubini.subst_parameters,
    PrimeRemainderVariableFiniteEuler.subst_weightData, PTm.subst_add]
  refine axis_congr (residue_at weightBody _ _ _ _ _).eqSymm
    (axis_multiply _ _ ?_ (radius_axis _ one (le_refl _)))
  exact axis_congr (weight_at _ _ _ _ _).eqSymm (weight_axis _ _ _ _ _)

def error (q X : PTm n) := X*(binaryLength X*(succ (count q)*(twistCost+two)))

/-- The precision of the signed character approximation is independent of
the logarithm and root clocks. -/
theorem close (q d c l K b m X r s : PTm n) (src : Γ ⊢[PRAAx] source q d)
    (hs : Γ ⊢[PRAAx] le (r+binaryLength (error q X)) s)
    (hp : Γ ⊢[PRAAx] le (twistPhaseClock d s) c)
    (hr : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q s)) c) :
    Γ ⊢[PRAAx] distanceBounded (residue q d c l K b m X)
      (observedMean q d c l K b m X) one (unit r) := by
  let x := weightData l K (b+m) b
  let P := parameters q d c x
  let f := residueBody weightBody
  let g := weightedBody weightBody
  let A := binaryLength X*(succ (count q)*(twistCost+two))
  have pos := unit_positive (Γ := Γ) s
  unfold source at src
  ipra_rcases src as ⟨hq,hd,ho,hc⟩
  refine dyadic_rescale (binary_length_correct _).andE₁ hs
    (distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _)
      (distance_mul_left_one pos (mean_factor_bound q hq)
        (sum_distance_of_counterexample f g X P P A (unit s) pos ?_)))
  let w := counterexample f g X P P A (unit s)
  ipra_wk *
  exact distance_congr
    ((residue_at weightBody q d c x w).eqTrans (qmul_congr (weight_at l K (b+m) b w) (.eqRefl _))).eqSymm
    ((weighted_at weightBody q d c x w).eqTrans (qmul_congr (weight_at l K (b+m) b w) (.eqRefl _))).eqSymm
    (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one pos
      (observed_weight_cap l K b m (succ w) _ (le_trans Prf.hyp0 (binary_length_correct X).andE₁))
      (distance_symmetric _ _ _ _ pos
        (signed_column_comparison q d c (succ w) s (Common.one_le_succ w) hq hd ho hc hp hr)))

#print axioms real
#print axioms close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorResidue
