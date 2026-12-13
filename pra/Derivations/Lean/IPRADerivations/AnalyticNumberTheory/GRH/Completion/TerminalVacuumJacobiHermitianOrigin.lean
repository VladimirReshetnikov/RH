import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHermitianSection
import IPRADerivations.Analysis.Euler.Integration.Decay.Quadrature.GaussianEulerDecayQuadratureAtZero
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameConjugation

/-! The native CM section in its original Hermitian gauge has
unit value at the origin. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHermitianOrigin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianEulerDecayMesh (observation observation_numerator_congr)
open GaussianNameArithmetic (multiplyF multiplyData multiply_equivalent)
open GaussianNameConjugation (pointwiseEqual equal_samples_cross)
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal cross_refl cross_symm cross_trans)
open GaussianNameReciprocal (name_fast product_one_left)
open GaussianNameRingLaws (oneF one_at one_fast one_name_cross multiply_one multiply_unit_left)
open TerminalVacuumJacobiChartOverlap (tF jF jData)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiHermitianBasis (normNumerator exponentDenominator denominator_positive)
open TerminalVacuumJacobiHermitianSection (factorData factorClock factorHeight inverseF inverseData sectionF sectionData
  factor_at factor_name factor_apart)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "o" => ZT.ofNat zero

private theorem numerator_zero (d : PTm n) : Γ ⊢[PRAAx] normNumerator d o o ≐ zero := by
  have h : Γ ⊢[PRAAx] ZT.eq (TerminalVacuumJacobiHermitianBasis.realCoordinate o o) o := by
    ipra_lc [TerminalVacuumJacobiHermitianBasis.realCoordinate]
  have hZ := LeanProofs.IPRA.Foundations.GapDecision.zabs_congr (ZT.toZ_eq h)
  have zeroAbs : Γ ⊢[PRAAx] zabs (o : ZT n) ≐ zero := by
    change Γ ⊢[PRAAx] monus zero zero+monus zero zero ≐ zero
    exact (congrAdd (monus_self zero) (monus_self zero)).eqTrans (zero_add zero)
  have hX := hZ.eqTrans zeroAbs
  unfold normNumerator
  exact ((congrAdd (congrMul hX hX) (congrMul (.eqRefl d) (congrMul zeroAbs zeroAbs))).eqTrans (by ipra_ring))

/-- Every named observation of the canonical Hermitian weight at
the zero point reads exactly one. -/
theorem factor_origin_at (N d j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] ap2 tF j (factorData N d o o) ≐ GaussianRationalSyntheticDivision.qone := by
  let p := factorClock d j o o
  let A := numerator d p
  let D := denominator p*exponentDenominator d N
  have hD := Common.one_le_mul _ _ (coefficient_range d p hd).andE₁ (denominator_positive d N hd hN)
  have e : Γ ⊢[PRAAx] A*normNumerator d o o ≐ zero :=
    (congrMul (.eqRefl A) (numerator_zero d)).eqTrans (mul_zero A)
  exact (factor_at N d j o o).eqTrans ((observation_numerator_congr _ _ D p e).eqTrans
    (GaussianEulerDecayQuadratureAtZero.zero_observation D p hD))

private theorem factor_origin (N d x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent tF oneF (factorData N d o o) x := by
  apply equal_samples_cross _ _ _ _ (factor_name N d o o hN hd) (one_fast x)
  unfold pointwiseEqual
  ipra_enter with [hN,hd] using [TerminalVacuumJacobiHermitianSection.subst_factorData,ZT.subst_ofNat]
  ipra_scope j sh Δ
  exact (factor_origin_at (sh N) (sh d) j hN hd).eqTrans (one_at j (sh x)).eqSymm

/-- At the origin the inverse Hermitian factor and the original
normalized theta value are both one. -/
theorem section_origin (d : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent sectionF oneF (sectionData one d o o) (jData one d o o) := by
  let X := factorData one d o o
  let Y := inverseData one d o o
  let Z := jData one d o o
  have hX := factor_name one d o o (le_refl one) hd
  have hx := factor_apart one d o o (le_refl one) hd
  have hY := name_fast tF (factorHeight d o o) X hX hx
  have hZ := TerminalVacuumJacobiPointName.point_name one d o o (le_refl one) hd
  have weightOne := factor_origin one d Y (le_refl one) hd
  have reduce := multiply_equivalent inverseF inverseF tF oneF Y Y X Y hY hY hX (one_fast Y)
    (cross_to_diagonal _ _ _ _ (cross_refl _ _ hY))
    (cross_to_diagonal _ _ _ _ weightOne)
  have inverseOne : Γ ⊢[PRAAx] crossEquivalent inverseF oneF Y X :=
    cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (multiply_one inverseF Y hY))
      (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ reduce) (product_one_left tF _ X hX hx))
  have evaluate := multiply_unit_left inverseF jF Y Z X hY hZ inverseOne
  apply cross_trans _ _ _ _ _ _ evaluate
  apply equal_samples_cross _ _ _ _ hZ (one_fast Z)
  unfold pointwiseEqual
  ipra_enter with [hd] using [jData,TerminalVacuumJacobiPointName.subst_data,ZT.subst_ofNat,one]
  ipra_scope j sh Δ
  exact (TerminalVacuumJacobiPointName.name_at_origin j (sh d) hd).eqTrans (one_at j (Syn.shift Z)).eqSymm

#print axioms factor_origin_at
#print axioms section_origin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHermitianOrigin
