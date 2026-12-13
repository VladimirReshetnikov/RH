import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectRadial

/-! Oddness of the normalized Weierstrass sigma name. Reflection of
the twisted section contributes the sign. The inverse Hermitian
weight is even and the normalizing scalar is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaOdd

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open GaussianNameEquivalence (crossEquivalent cross_symm)
open GaussianNameRingLaws (negativeF negativeData)
open TerminalVacuumJacobiChartOverlap (jF jData)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (name mulData)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress gaugeIndex)
open TerminalVacuumJacobiSigmaName (twistedF twistedData candidateF candidateData)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma)
open TerminalVacuumJacobiSigmaReflectJacobi (reflected_shift correction)
open TerminalVacuumJacobiSigmaReflectPhase (reflected_phase)
open TerminalVacuumJacobiSigmaScalarComparison (scalar_name)
open TerminalVacuumJacobiSummand (order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem twisted_odd (B d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent twistedF (negativeF twistedF)
      (twistedData B d (-a) (-b)) (negativeData (twistedData B d a b)) := by
  let N := two*B
  let x := halfAddress B a
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hP := order_positive N hN
  have base := TerminalVacuumJacobiPointName.point_name N d x b hN hd
  have turn := reflected_phase N x b hN
  have point := reflected_shift B d a b hB hd
  dsimp only at point
  ipra_name_ring with [base,turn,cross_symm _ _ _ _ point, name _ (gaugeIndex N (-b)) hP,
    name _ (gaugeIndex N b) hP,name _ (correction N x b) hP]
    using [twistedF,twistedData,mulData,phaseF,jF,jData,N,x]

theorem sigma_odd (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent sigmaF (negativeF sigmaF)
      (sigma B d H (-a) (-b)) (negativeData (sigma B d H a b)) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have radial := TerminalVacuumJacobiSigmaReflectRadial.even (two*B) d a b hN hd
  have hP := order_positive (two*B) hN
  have base := TerminalVacuumJacobiPointName.point_name (two*B) d (halfAddress B a) b hN hd
  have mirror := TerminalVacuumJacobiPointName.point_name (two*B) d (halfAddress B (-a)) (-b) hN hd
  ipra_name_ring with [scalar_name d H hd,radial,twisted_odd B d a b hB hd,
    name _ (gaugeIndex (two*B) (-b)) hP,name _ (gaugeIndex (two*B) b) hP,base,mirror]
    using [sigmaF,sigma,candidateF,candidateData,twistedF,twistedData,jF,jData]

def statement (B d H u v : PTm n) :=
  let a := decode u
  let b := decode v
  (le one B ⋏ le (num 5) d) ⟶ crossEquivalent sigmaF (negativeF sigmaF)
    (sigma B d H (-a) (-b)) (negativeData (sigma B d H a b))

theorem odd_law (B d H u v : PTm n) : Γ ⊢[PRAAx] statement B d H u v := by
  refine .impI ?_
  have h : (le one B ⋏ le (num 5) d) :: Γ ⊢[PRAAx] le one B ⋏ le (num 5) d := Prf.hyp0
  exact sigma_odd B d H (decode u) (decode v) h.andE₁ h.andE₂

theorem odd_law_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (statement (var 0) (var 1) (var 2) (var 3) (var 4)) :=
  closeUniv 5 (odd_law _ _ _ _ _)

#print axioms twisted_odd
#print axioms sigma_odd
#print axioms odd_law
#print axioms odd_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaOdd
