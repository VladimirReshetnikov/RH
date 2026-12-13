import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodFactor

/-! Two representations of the same CM point give the same
Hermitian factor. The common denominator need not be reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodNorm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_to_diagonal)
open GaussianNameReciprocal (names_equivalent)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiCoordinateScale (scaled signed_scale)
open TerminalVacuumJacobiHermitianBasis (normNumerator realCoordinate exponentDenominator denominator_positive)
open TerminalVacuumJacobiHermitianSection (factorData factor_name factor_apart inverseF inverseData)
open TerminalVacuumJacobiSigmaFactorScale (norm_scale)
open TerminalVacuumJacobiSigmaRadialScale (radial_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem norm_eq (N M d : PTm n) (a b r s : ZT n)
    (ea : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*a) (ZT.ofNat N*r))
    (eb : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*b) (ZT.ofNat N*s)) :
    Γ ⊢[PRAAx] normNumerator d a b*(M*M) ≐ normNumerator d r s*(N*N) := by
  have line : Γ ⊢[PRAAx] ZT.eq (realCoordinate (scaled M a) (scaled M b))
      (realCoordinate (scaled N r) (scaled N s)) := by
    ipra_lc [realCoordinate] 2*ZT.toZ_eq (signed_scale (Γ := Γ) M a) + 2*ZT.toZ_eq ea -
      2*ZT.toZ_eq (signed_scale (Γ := Γ) N r) + ZT.toZ_eq (signed_scale (Γ := Γ) M b) +
      ZT.toZ_eq eb - ZT.toZ_eq (signed_scale (Γ := Γ) N s)
  have second : Γ ⊢[PRAAx] ZT.eq (scaled M b) (scaled N s) := by
    ipra_lc ZT.toZ_eq (signed_scale (Γ := Γ) M b) + ZT.toZ_eq eb - ZT.toZ_eq (signed_scale (Γ := Γ) N s)
  have x := zabs_congr (ZT.toZ_eq line)
  have y := zabs_congr (ZT.toZ_eq second)
  refine (norm_scale M d a b).eqSymm.eqTrans (.eqTrans ?_ (norm_scale N d r s))
  exact congrAdd (congrMul x x) (congrMul (.eqRefl d) (congrMul y y))

theorem factor_equiv (N M d : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ea : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*a) (ZT.ofNat N*r))
    (eb : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*b) (ZT.ofNat N*s)) :
    Γ ⊢[PRAAx] crossEquivalent tF tF (factorData N d a b) (factorData M d r s) := by
  let A := exponentDenominator d N*(M*M)
  let S := normNumerator d a b*(M*M)
  have left := radial_scale d _ (normNumerator d a b) A S (M*M) hd (denominator_positive d N hd hN)
    (Common.one_le_mul _ _ hM hM) (.eqRefl _) (.eqRefl _)
  have right := radial_scale d _ (normNumerator d r s) A S (N*N) hd (denominator_positive d M hd hM)
    (Common.one_le_mul _ _ hN hN) (by unfold A exponentDenominator; ipra_ring) (norm_eq N M d a b r s ea eb)
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ left) right

theorem inverse_equiv (N M d : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ea : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*a) (ZT.ofNat N*r))
    (eb : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*b) (ZT.ofNat N*s)) :
    Γ ⊢[PRAAx] crossEquivalent inverseF inverseF (inverseData N d a b) (inverseData M d r s) :=
  names_equivalent tF tF _ _ _ _ (factor_name N d a b hN hd) (factor_name M d r s hM hd)
    (factor_apart _ _ _ _ hN hd) (factor_apart _ _ _ _ hM hd)
    (cross_to_diagonal _ _ _ _ (factor_equiv N M d a b r s hN hM hd ea eb))

#print axioms factor_equiv
#print axioms inverse_equiv

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodNorm
