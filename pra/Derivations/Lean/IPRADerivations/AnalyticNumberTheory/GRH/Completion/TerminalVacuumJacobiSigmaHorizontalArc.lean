import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHorizontalSum

/-! Two actual signed root observations separated cyclically by at most a sixth of a turn have a sum of magnitude at least 974/1000. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalArc

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalHorner (qmul qadd qmul_canonical ofGaussian_represents)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalSyntheticDivision (qone qadd_sub_cancel)
open GaussianDominantPairAlgebra (radiusPoint)
open CharacterRootObservation (rootSample phaseInput)
open CharacterRootPhaseArithmetic (phaseInput_scale_order)
open CharacterRootUnitReserve (root_sample_unit_reserve)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget rootSample_product_nonwrapped_of_order)
open TerminalVacuumJacobiSigmaBandPhase (phase_bound)
open TerminalVacuumJacobiOriginFloor (phaseClock)
open CharacterRootObservation (subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianDominantPairAlgebra (radius_bounded)
open MetricTactics (bounded_sum_same)
open TerminalVacuumJacobiSigmaHorizontalQuarter (chord)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalLowerOrder (lower_mono)
open TerminalVacuumJacobiSigmaHorizontalSquare (square)
open TerminalVacuumJacobiSigmaHorizontalSum (arc phase)
open TerminalVacuumJacobiNormalizer (phaseFloor)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open TerminalVacuumSignedPhaseMod (same_residue)
open TerminalVacuumSignedPhaseAdd (budget phase_product)
open private reduced_natural from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd

variable {n : ℕ} {Γ : List (Fm PTm n)}

def root (p P : PTm n) (a : ZT n) := rootSample p P (remainder a P)

private theorem bound (u v z : PTm n)
    (hu : Γ ⊢[PRAAx] lower u (num 93) (num 100))
    (hz : Γ ⊢[PRAAx] lower (qadd qone z) (num 1049) (num 1000))
    (he : Γ ⊢[PRAAx] distanceBounded (qmul u z) v one (num 1000)) :
    Γ ⊢[PRAAx] lower (qadd u v) (num 974) (num 1000) := by
  have hD : Γ ⊢[PRAAx] le one (num 1000) := by ipra_le!
  have h100 : Γ ⊢[PRAAx] le one (num 100) := by ipra_le!
  have ref := product_lower _ _ _ _ _ _ h100 hD hu hz
  have eq : Γ ⊢[PRAAx] qsub (qmul u z) v ≐ qsub (qmul u (qadd qone z)) (qadd u v) := by
    ipra_gauss_eq
  exact lower_after_error _ _ _ one _ (le_refl _) hD
    (lower_mono _ _ _ _ _ (Common.one_le_mul _ _ h100 hD) hD (by ipra_le 57000) ref)
    (bound_congr eq (.eqRefl _) (.eqRefl _) he)

theorem pair (p P t r : PTm n) (a b k : ZT n)
    (hP : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] le (num 6*r) P)
    (hp : Γ ⊢[PRAAx] le (phaseFloor n) p) (ht : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hB : Γ ⊢[PRAAx] le (budget*num 1000) (unit t))
    (e : Γ ⊢[PRAAx] ZT.eq (a+ZT.ofNat r-b) (ZT.ofNat P*k)) :
    Γ ⊢[PRAAx] lower (qadd (root p P a) (root p P b)) (num 974) (num 1000) := by
  have small : Γ ⊢[PRAAx] lt r P := by
    refine .orE (lt_or_le r P) Prf.hyp0 ?_
    have big : le P r :: Γ ⊢[PRAAx] le P r := Prf.hyp0
    have bad : le P r :: Γ ⊢[PRAAx] le one zero := by ipra_le 6*sl big+sl hr.wk+5*sl hP.wk+4
    exact .botE _ (succ_ne_zero (le_antisymm bad (zero_le _)))
  have raw := phase_product p P t a (ZT.ofNat r) hP ht
  have f : Γ ⊢[PRAAx] root p P (ZT.ofNat r) ≐ rootSample p P r := by
    unfold root
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl P,reduced_natural P r hP small] using [subst_rootSample]
  have g : Γ ⊢[PRAAx] root p P (a+ZT.ofNat r) ≐ root p P b := by
    unfold root
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl P,same_residue P _ _ _ hP e] using [subst_rootSample]
  have dist := distance_congr (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) f) g
    (.eqRefl _) (.eqRefl _) raw
  exact bound _ _ _ (phase p P _ hP (le_of_lt (remainder_range a P hP)) (le_trans (le_add_right _ _) hp))
    (arc p P r hP hr hp) (distance_radius_mono _ _ _ _ _ _ (unit_positive t) (by ipra_le!)
      (le_congr (.eqRefl _) (one_mul _).eqSymm hB) dist)

#print axioms pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalArc
