import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHorizontalQuarter

/-! Read a half-angle square at the original observation precision. This also gives a 9/10 bound on the half-angle chord for exponents up to a sixth of a turn. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalSquare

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

theorem square (p h r : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (num 552) p) :
    let z := rootSample p (two*h) r
    Γ ⊢[PRAAx] distanceBounded (qmul z z) (rootSample p h r) one (num 1000) := by
  intro z
  let t : PTm n := num 26
  have late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p :=
    le_congr (by unfold t phasePrecisionFloor; ipra_ring) (.eqRefl _) hp
  have hE := Common.one_le_mul _ _ Common.one_le_two hh
  have hs : Γ ⊢[PRAAx] le r (two*h) := le_trans hr (by ipra_le!)
  have raw := rootSample_product_nonwrapped_of_order p _ _ _ t hE hs hs late
  have eq : Γ ⊢[PRAAx] rootSample p (two*h) (r+r) ≐ rootSample p (two*h) (two*r) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl (two*h),by ipra_ring] using [subst_rootSample]
  have budget : Γ ⊢[PRAAx] (productBudget : PTm n) ≐ num 13124 := by
    unfold productBudget
    exact (congrAdd (congrMul (.eqRefl _) (pw_numeral 3 8)) (.eqRefl _)).eqTrans (by ipra_ring)
  refine distance_radius_mono _ _ _ _ _ _ (unit_positive t) (by ipra_le!) ?_
    (distance_congr (.eqRefl _) (eq.eqTrans (rootSample_scale_order p h r two hh Common.one_le_two))
      (.eqRefl _) (.eqRefl _) raw)
  exact le_congr (congrMul budget.eqSymm (.eqRefl _))
    (congrMul (.eqRefl _) (pw_numeral 2 26).eqSymm) (by ipra_le 53984864)

theorem half (p h r : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le (num 6*r) h)
    (hp : Γ ⊢[PRAAx] le (num 552) p) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p (two*h) r) qone (num 9) (num 10) := by
  let z := rootSample p (two*(two*h)) r
  have hE := Common.one_le_mul _ _ Common.one_le_two hh
  have hs : Γ ⊢[PRAAx] le r (two*h) := by ipra_le sl hr+5*𝔞 r+𝔞 h
  have hz := root_sample_unit_reserve p _ r (Common.one_le_mul _ _ Common.one_le_two hE)
    (le_trans hs (by ipra_le! : Γ ⊢[PRAAx] le (two*h) (two*(two*h)))) hp
  have hc : Γ ⊢[PRAAx] rootSample p (num 4*h) r ≐ z := by
    unfold z
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,by ipra_ring,.eqRefl r] using [subst_rootSample]
  have h64 : Γ ⊢[PRAAx] le one (num 64) := by ipra_le!
  have h9 : Γ ⊢[PRAAx] le one (num 9) := by ipra_le!
  have hD : Γ ⊢[PRAAx] le one (num 1000) := by ipra_le!
  have u : Γ ⊢[PRAAx] bounded qone (num 64) (num 64) :=
    bounded_radius_mono _ _ _ _ _ (le_refl _) h64 (by ipra_le!) (radius_bounded one one (le_refl _))
  have sum := bounded_sum_same h64 hz u
  have dif := distance_congr hc (.eqRefl _) (.eqRefl _) (.eqRefl _) (chord p h r hh hr)
  have prod := bounded_product _ _ _ _ _ _ h9 h64 dif sum
  have eq : Γ ⊢[PRAAx] qmul (qsub z qone) (qadd z qone) ≐ qsub (qmul z z) qone := by
    ipra_gauss_eq
  have near : Γ ⊢[PRAAx] distanceBounded (qmul z z) qone (num 899) (num 1000) :=
    bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ h9 h64) hD (by ipra_le!)
      (bound_congr eq (.eqRefl _) (.eqRefl _) prod)
  exact distance_radius_mono _ _ _ _ _ _ hD (by ipra_le!) (by ipra_le!)
    (distance_triangle_same _ _ _ _ _ _ hD (distance_symmetric _ _ _ _ hD (square p _ r hE hs hp)) near)

#print axioms square
#print axioms half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalSquare
