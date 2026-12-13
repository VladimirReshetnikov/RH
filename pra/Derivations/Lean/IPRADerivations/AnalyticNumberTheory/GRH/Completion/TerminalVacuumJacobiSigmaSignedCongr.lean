import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaMeshScale

/-! Changing the positive and negative representatives of either
integer leaves sigma unchanged. Split this check into the phase,
the translated Jacobi point and the unshifted Hermitian weight. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSignedCongr

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_refl)
open GaussianNameReciprocal (name_fast nameData subst_nameData)
open TerminalVacuumJacobiChartOverlap (tF jF jData)
open TerminalVacuumJacobiChartTransitionInverse (radialHeight)
open TerminalVacuumJacobiHermitianBasis (normNumerator realCoordinate exponentDenominator)
open TerminalVacuumJacobiHermitianSection (inverseF inverseData factor_name factor_apart)
open TerminalVacuumJacobiNamedPhaseAdd (name modulus)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress gaugeIndex)
open TerminalVacuumJacobiSigmaName (twistedF twistedData twisted_name candidateF candidateData)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma)
open TerminalVacuumJacobiSigmaScalarComparison (scalar_name)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumJacobiTransitionName (radialData subst_radialData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem inverse_eq (N d : PTm n) (a b u v : ZT n)
    (ea : Γ ⊢[PRAAx] ZT.eq a u) (eb : Γ ⊢[PRAAx] ZT.eq b v) :
    Γ ⊢[PRAAx] inverseData N d a b ≐ inverseData N d u v := by
  have line : Γ ⊢[PRAAx] ZT.eq (realCoordinate a b) (realCoordinate u v) := by
    ipra_lc [realCoordinate] 2*ZT.toZ_eq ea+ZT.toZ_eq eb
  have left := zabs_congr (ZT.toZ_eq line)
  have right := zabs_congr (ZT.toZ_eq eb)
  have same : Γ ⊢[PRAAx] normNumerator d a b ≐ normNumerator d u v :=
    congrAdd (congrMul left left) (congrMul (.eqRefl d) (congrMul right right))
  unfold inverseData TerminalVacuumJacobiHermitianSection.factorHeight TerminalVacuumJacobiHermitianSection.factorData
  ipra_congr (nameData (radialHeight (var 0) (var 1)) (radialData (var 2) (var 1) (var 0)) : PTm 3)
    with [.eqRefl d,same,.eqRefl (exponentDenominator d N)]
    using [subst_nameData,subst_radialData,TerminalVacuumJacobiSigmaChartModulus.subst_radialHeight]

theorem twisted_congr (B d : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ea : Γ ⊢[PRAAx] ZT.eq a u) (eb : Γ ⊢[PRAAx] ZT.eq b v) :
    Γ ⊢[PRAAx] crossEquivalent twistedF twistedF (twistedData B d a b) (twistedData B d u v) := by
  let N := two*B
  let P := phaseOrder N
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hP := order_positive N hN
  have index := modulus P (gaugeIndex N b) (gaugeIndex N v) (ZT.ofNat zero) hP
    (by ipra_lc [gaugeIndex] -(Groth.ι (Q.mk Γ (num 4*N)))*ZT.toZ_eq eb)
  have point := TerminalVacuumJacobiNameCoordinates.name_congr N d (halfAddress B a) (halfAddress B u)
    b v hN hd (by ipra_lc [halfAddress] ZT.toZ_eq ea) eb
  ipra_name_ring with [index,point] using [twistedF,twistedData,jF,jData,P,N]

theorem sigma_congr (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ea : Γ ⊢[PRAAx] ZT.eq a u) (eb : Γ ⊢[PRAAx] ZT.eq b v) :
    Γ ⊢[PRAAx] crossEquivalent sigmaF sigmaF (sigma B d H a b) (sigma B d H u v) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hi : Γ ⊢[PRAAx] pointCN inverseF (inverseData (two*B) d a b) :=
    name_fast tF _ _ (factor_name _ _ _ _ hN hd) (factor_apart _ _ _ _ hN hd)
  have same := cross_data_congr _ _ _ _ _ _ (.eqRefl _) (inverse_eq (two*B) d a b u v ea eb) (cross_refl _ _ hi)
  ipra_name_ring with [scalar_name d H hd,same,twisted_congr B d a b u v hB hd ea eb]
    using [sigmaF,sigma,candidateF,candidateData]

#print axioms twisted_congr
#print axioms sigma_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSignedCongr
