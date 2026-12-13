import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityIndex

/-! Exact products of Fourier modes at a common CM discriminant. Each name uses its native radial observation and signed angular clock. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityWaves

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (negativeF negativeData)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiNamedPhaseAdd (name data mulData multiplication modulus)
open TerminalVacuumJacobiPhaseName (nameF)
open TerminalVacuumJacobiSigmaParityIndex (lane column frequency norm energy angle twist sign)
open TerminalVacuumJacobiSigmaRadialAdd (radial_add)
open TerminalVacuumJacobiSigmaReflectPhase (antipode negative_unit)
open TerminalVacuumJacobiSummand (phaseOrder order_positive wave)
open TerminalVacuumJacobiTransitionName (radialData radial_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (N : PTm n) := (two*N)*(two*N)
def modeF := multiplyF tF nameF
def mode (N d A : PTm n) (i : ZT n) :=
  multiplyData tF nameF (radialData (denominator N) A d) (data (phaseOrder N) i)

theorem positive (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (denominator N) := by
  have h := Common.one_le_mul _ _ Common.one_le_two hN
  exact Common.one_le_mul _ _ h h

theorem mode_name (N d A : PTm n) (i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN modeF (mode N d A i) :=
  multiply_fast _ _ _ _ (radial_name _ _ _ (positive N hN) hd) (name _ _ (order_positive N hN))

def pairF := multiplyF modeF modeF
def pair (N d A B : PTm n) (i j : ZT n) :=
  multiplyData modeF modeF (mode N d A i) (mode N d B j)

theorem merge (N d A B C : PTm n) (i j : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (add : Γ ⊢[PRAAx] A+B ≐ C) :
    Γ ⊢[PRAAx] crossEquivalent pairF modeF (pair N d A B i j) (mode N d C (i+j)) := by
  have hP := order_positive N hN
  have hD := positive N hN
  ipra_name_ring with [radial_name _ A _ hD hd,radial_name _ B _ hD hd,radial_add _ A B C _ hD hd add,
    name _ i hP,name _ j hP,multiplication _ i j hP]
    using [pairF,pair,modeF,mode,mulData]

theorem equal (N d C : PTm n) (i j k : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (turn : Γ ⊢[PRAAx] ZT.eq (i-j) (ZT.ofNat (phaseOrder N)*k)) :
    Γ ⊢[PRAAx] crossEquivalent modeF modeF (mode N d C i) (mode N d C j) :=
  NameTactics.multiply_cross (radial_name _ _ _ (positive N hN) hd)
    (modulus _ _ _ _ (order_positive N hN) turn)

theorem opposite (N d C : PTm n) (i j k : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (turn : Γ ⊢[PRAAx] ZT.eq (i-(antipode N+j)) (ZT.ofNat (phaseOrder N)*k)) :
    Γ ⊢[PRAAx] crossEquivalent modeF (negativeF modeF) (mode N d C i) (negativeData (mode N d C j)) := by
  refine cross_trans _ _ _ _ _ _ (equal N d C _ _ _ hN hd turn) ?_
  have hP := order_positive N hN
  have split := cross_symm _ _ _ _ (multiplication _ (antipode N) j hP)
  ipra_name_ring with [split,negative_unit N hN,name _ j hP,radial_name _ C d (positive N hN) hd]
    using [modeF,mode,mulData]

#print axioms positive
#print axioms mode_name
#print axioms merge
#print axioms equal
#print axioms opposite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityWaves
