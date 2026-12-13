import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakCancel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakApart

/-! The finite Jacobi test supplies an explicit inverse for the shifted and normalized sigma name. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakUndo

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameReciprocal (apart nameF nameData name_fast product_one)
open GaussianNameRingLaws (oneF zeroF)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiChartOverlap (jF jData tF)
open TerminalVacuumJacobiHermitianSection (factorData factor_name)
open TerminalVacuumJacobiNamedPhaseAdd (name data mulData)
open TerminalVacuumJacobiPointName (point_name)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress gaugeIndex)
open TerminalVacuumJacobiSigmaHalfScalar (restoreF restore restore_name restore_unit)
open TerminalVacuumJacobiSigmaName (candidateF candidateData twistedF twistedData twisted_name)
open TerminalVacuumJacobiSigmaPeakApart (hit)
open TerminalVacuumJacobiSigmaPeakJacobi (accuracy)
open TerminalVacuumJacobiSigmaPeriodFactor (inverse_name inverse_pair)
open TerminalVacuumJacobiSigmaScalarComparison (scalar_name)
open TerminalVacuumJacobiSummand (order_positive phaseOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "pF" => TerminalVacuumJacobiPhaseName.nameF

def ungaugeF := multiplyF pF (nameF jF)
def ungauge (B d : PTm n) (a b : ZT n) :=
  let N := two*B
  multiplyData pF (nameF jF) (data (phaseOrder N) (-(gaugeIndex N b)))
    (nameData (accuracy d) (jData N d (halfAddress B a) b))

def undoF := multiplyF (multiplyF restoreF tF) ungaugeF
def undo (B d H : PTm n) (a b : ZT n) :=
  multiplyData (multiplyF restoreF tF) ungaugeF
    (multiplyData restoreF tF (restore d H) (factorData (two*B) d a b)) (ungauge B d a b)

theorem ungauge_name (B d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] hit (two*B) d (halfAddress B a) b) :
    Γ ⊢[PRAAx] pointCN ungaugeF (ungauge B d a b) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  exact multiply_fast _ _ _ _ (name _ _ (order_positive _ hN))
    (name_fast _ _ _ (point_name _ _ _ _ hN hd) ht)

theorem ungauge_unit (B d z : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] hit (two*B) d (halfAddress B a) b) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF twistedF ungaugeF) oneF
      (multiplyData twistedF ungaugeF (twistedData B d a b) (ungauge B d a b)) z := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hP := order_positive _ hN
  have hj := point_name _ d (halfAddress B a) b hN hd
  ipra_name_ring with [hj,name_fast _ _ _ hj ht,product_one _ _ _ hj ht,
    name _ (gaugeIndex (two*B) b) hP,name _ (-(gaugeIndex (two*B) b)) hP,
    TerminalVacuumJacobiSigmaPhaseInverse.inverse _ z (gaugeIndex (two*B) b) hP]
    using [twistedF,twistedData,jF,jData,mulData,ungaugeF,ungauge]

theorem undo_name (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] hit (two*B) d (halfAddress B a) b) :
    Γ ⊢[PRAAx] pointCN undoF (undo B d H a b) :=
  multiply_fast _ _ _ _ (multiply_fast _ _ _ _ (restore_name d H hd)
    (factor_name _ _ _ _ (Common.one_le_mul _ _ Common.one_le_two hB) hd))
    (ungauge_name B d a b hB hd ht)

theorem undo_unit (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] hit (two*B) d (halfAddress B a) b) :
    let x := sigma B d H a b
    Γ ⊢[PRAAx] crossEquivalent (multiplyF sigmaF undoF) oneF
      (multiplyData sigmaF undoF x (undo B d H a b)) x := by
  intro x
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  ipra_name_ring with [scalar_name d H hd,restore_name d H hd,restore_unit d H x hd,
    factor_name _ d a b hN hd,inverse_name _ d a b hN hd,inverse_pair _ d a b hN hd,
    twisted_name B d a b hB hd,ungauge_name B d a b hB hd ht,ungauge_unit B d x a b hB hd ht]
    using [x,sigmaF,sigma,candidateF,candidateData,undoF,undo]

#print axioms ungauge_name
#print axioms ungauge_unit
#print axioms undo_name
#print axioms undo_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakUndo
