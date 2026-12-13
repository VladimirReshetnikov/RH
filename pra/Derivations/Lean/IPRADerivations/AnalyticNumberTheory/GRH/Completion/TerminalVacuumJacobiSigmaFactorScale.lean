import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaRadialScale

/-! Changing the mesh multiplies the Hermitian norm numerator
and the exponent denominator by the same square. This identifies
the actual native decay factors. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaFactorScale

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open GaussianNameEquivalence (crossEquivalent)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiCoordinateScale (scaled signed_scale)
open TerminalVacuumJacobiHermitianBasis (normNumerator realCoordinate exponentDenominator denominator_positive)
open TerminalVacuumJacobiHermitianSection (factorData)
open TerminalVacuumJacobiSigmaRadialScale (radial_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_scale (m d : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] normNumerator d (scaled m a) (scaled m b) ≐ normNumerator d a b*(m*m) := by
  have line : Γ ⊢[PRAAx] ZT.eq (realCoordinate (scaled m a) (scaled m b))
      (ZT.ofNat m*realCoordinate a b) := by
    apply ZT.derive
    simp only [realCoordinate,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,
      ZT.toZ_eq (signed_scale (Γ := Γ) m a),ZT.toZ_eq (signed_scale (Γ := Γ) m b)]
    ring
  have x := (zabs_congr (ZT.toZ_eq line)).eqTrans (zabs_scale m _)
  have y := (zabs_congr (ZT.toZ_eq (signed_scale (Γ := Γ) m b))).eqTrans (zabs_scale m b)
  unfold normNumerator
  exact (congrAdd (congrMul x x) (congrMul (.eqRefl d) (congrMul y y))).eqTrans (by ipra_ring)

theorem factor_scale (m B d : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent tF tF
      (factorData (two*(m*B)) d (scaled m a) (scaled m b)) (factorData (two*B) d a b) := by
  have hR := denominator_positive d (two*B) hd (Common.one_le_mul _ _ Common.one_le_two hB)
  exact radial_scale d _ _ _ _ (m*m) hd hR (Common.one_le_mul _ _ hm hm)
    (by unfold exponentDenominator; ipra_ring) (norm_scale m d a b)

#print axioms norm_scale
#print axioms factor_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaFactorScale
