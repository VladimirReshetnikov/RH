import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaShiftGauge
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-! The shifted holomorphic chart is the native sigma candidate
times the unshifted gauge and Hermitian weight. The separation
of the two weights keeps their denominators independent. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaShiftChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open GaussianNameReciprocal (name_fast product_one)
open TerminalVacuumJacobiChartOverlap (gF gData jF jData tF tData cF cData)
open TerminalVacuumJacobiHermitianSection (factorData factorHeight factor_name factor_apart)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress gaugeIndex)
open TerminalVacuumJacobiSigmaName (twistedF twistedData candidateF candidateData candidate_name twisted_name)
open TerminalVacuumJacobiSigmaShiftGauge (twist shifted_gauge)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted_chart (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF gF twistedF) cF
      (multiplyData gF twistedF (gData N d H a b) (twistedData B d a b))
      (cData N d H (halfAddress B a) b) := by
  intro N
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have gate := shifted_gauge B d H a b hN hd
  have chart := TerminalVacuumJacobiGaugeIdentification.named_equivalence N d H (halfAddress B a) b hN hd
  have hp := TerminalVacuumJacobiNamedPhaseAdd.name (phaseOrder N) (gaugeIndex N b) (order_positive N hN)
  have hg (x : ZT n) := TerminalVacuumJacobiGaugeName.point_name N d H x b hN hd
  have hj := TerminalVacuumJacobiPointName.point_name N d (halfAddress B a) b hN hd
  refine cross_trans _ _ _ _ _ _ ?_ chart
  dsimp only at gate
  ipra_name_ring with [gate,hp,hg a,hg (halfAddress B a),hj]
    using [N,twistedF,twistedData,twist,TerminalVacuumJacobiGaugeIdentification.productF,
      TerminalVacuumJacobiGaugeIdentification.productData,gData,jData,gF,jF]

def weightedF : PR 2 := multiplyF tF candidateF

def weightedData (B d : PTm n) (a b : ZT n) :=
  multiplyData tF candidateF (factorData (two*B) d a b) (candidateData B d a b)

theorem weighted (B d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent weightedF twistedF (weightedData B d a b) (twistedData B d a b) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hf := factor_name (two*B) d a b hN hd
  have apart := factor_apart (two*B) d a b hN hd
  let I := TerminalVacuumJacobiHermitianSection.inverseData (two*B) d a b
  have hi : Γ ⊢[PRAAx] pointCN TerminalVacuumJacobiHermitianSection.inverseF I := name_fast tF _ _ hf apart
  have unit : Γ ⊢[PRAAx] crossEquivalent (multiplyF tF TerminalVacuumJacobiHermitianSection.inverseF)
      GaussianNameRingLaws.oneF (multiplyData tF TerminalVacuumJacobiHermitianSection.inverseF
        (factorData (two*B) d a b) I) (factorData (two*B) d a b) := product_one tF _ _ hf apart
  have ht := twisted_name B d a b hB hd
  ipra_name_ring with [hf,hi,unit,ht] using [weightedF,weightedData,candidateF,candidateData,
    I]

#print axioms shifted_chart
#print axioms weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaShiftChart
