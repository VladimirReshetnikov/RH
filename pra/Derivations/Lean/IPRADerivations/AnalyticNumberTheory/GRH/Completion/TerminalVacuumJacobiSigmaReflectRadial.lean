import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSignedCongr

/-! The inverse Hermitian multiplier uses the same literal point data at opposite addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectRadial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_neg zabs_congr)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_refl)
open GaussianNameReciprocal (name_fast nameData subst_nameData)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiChartTransitionInverse (radialHeight)
open TerminalVacuumJacobiHermitianBasis (normNumerator realCoordinate exponentDenominator)
open TerminalVacuumJacobiHermitianSection (inverseF inverseData factor_name factor_apart)
open TerminalVacuumJacobiTransitionName (radialData subst_radialData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_data (N d : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] inverseData N d (-a) (-b) ≐ inverseData N d a b := by
  have line : Γ ⊢[PRAAx] ZT.eq (realCoordinate (-a) (-b)) (-realCoordinate a b) := by
    ipra_lc [realCoordinate]
  have left := (zabs_congr (ZT.toZ_eq line)).eqTrans (zabs_neg _)
  have right := zabs_neg (Γ := Γ) b
  have same : Γ ⊢[PRAAx] normNumerator d (-a) (-b) ≐ normNumerator d a b :=
    congrAdd (congrMul left left) (congrMul (.eqRefl d) (congrMul right right))
  unfold inverseData TerminalVacuumJacobiHermitianSection.factorHeight TerminalVacuumJacobiHermitianSection.factorData
  ipra_congr (nameData (radialHeight (var 0) (var 1)) (radialData (var 2) (var 1) (var 0)) : PTm 3)
    with [.eqRefl d,same,.eqRefl (exponentDenominator d N)]
    using [subst_nameData,subst_radialData,TerminalVacuumJacobiSigmaChartModulus.subst_radialHeight]

theorem even (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent inverseF inverseF (inverseData N d (-a) (-b)) (inverseData N d a b) := by
  have hi : Γ ⊢[PRAAx] pointCN inverseF (inverseData N d (-a) (-b)) :=
    name_fast tF _ _ (factor_name _ _ _ _ hN hd) (factor_apart _ _ _ _ hN hd)
  exact cross_data_congr _ _ _ _ _ _ (.eqRefl _) (same_data N d a b) (cross_refl _ _ hi)

#print axioms same_data
#print axioms even

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectRadial
