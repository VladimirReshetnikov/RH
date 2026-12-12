import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeFrame

/-! The exceptional basis program uses only the two cofactor
polynomials, the frame data, and the actual signed gain. The three
monic relations certify the result without entering its computation. -/

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace TerminalLatticeSpan

ipra_subst scaled [TerminalIndexSplit.subst_dilate,RationalMonicScalarNorm.subst_multiplicationMatrix]
ipra_subst fieldBasis [subst_joint,subst_scaled,RationalMonicScalarNorm.subst_multiplicationMatrix]

end TerminalLatticeSpan

namespace TerminalIndexStack.Frames

structure SpanWitness where
  volume : PTm 2
  volumeDegree : PTm 2
  gamma : PTm 2
  gammaDegree : PTm 2
  left : PTm 2
  right : PTm 2
  leftDegree : PTm 2
  rightDegree : PTm 2
  leftQuotient : PTm 2
  rightQuotient : PTm 2
  leftWidth : PTm 2
  rightWidth : PTm 2
  leftLoss : PTm 2
  rightLoss : PTm 2
  gramRelation : PTm 2
  leftRelation : PTm 2
  rightRelation : PTm 2

variable (f : Frames) (a : Data 1) (s : SourceData) (P τ h r : PTm 1) (D : SpanWitness)

private theorem neg_pos (z : ZT n) : (-z).pos = z.neg := rfl
private theorem neg_neg (z : ZT n) : (-z).neg = z.pos := rfl

private theorem subst_gain {k : ℕ} (σ : Fin n → PTm k) (p x : PTm n) :
    Syn.subst σ (TerminalIndexSplit.gainFactor s r p x) =
      TerminalIndexSplit.gainFactor s r (Syn.subst σ p) (Syn.subst σ x) := by
  simp only [TerminalIndexSplit.gainFactor,RationalScalarPowerGaussianEmbedding.subst_power,
    TerminalIndexSplit.scalar,RationalPrimeValuation.subst_ratio,neg_pos,neg_neg,ZB.val,
    subst_inst2,subst_scalarAt,PTm.subst_add]

ipra_subst reducedGram [TerminalCorrectedGram.Data.D,TerminalCorrectedGram.Data.pairing,
  TerminalLocalPair.subst_scalar,TerminalCrossGram.subst_gram,TerminalIndexSplit.changed,
  TerminalWeightedPair.atInput,subst_inst2,subst_scalarAt]

ipra_subst spanBasis [TerminalLatticeSpan.subst_fieldBasis,subst_reducedGram,subst_residue,subst_gain,
  TerminalWeightedPair.atInput,TerminalCorrectedGram.Data.F,TerminalCrossScalar.subst_rows,subst_scalarAt]

def program : PTm 2 :=
  f.spanBasis a s r (var 0) (var 1) D.left D.right D.leftDegree D.rightDegree

theorem program_at (p x : PTm n) :
    inst2 (f.program a s r D) p x =
      f.spanBasis a s r p x (inst2 D.left p x) (inst2 D.right p x)
        (inst2 D.leftDegree p x) (inst2 D.rightDegree p x) := by
  simp only [program,inst2,subst_spanBasis,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

#print axioms program_at

end TerminalIndexStack.Frames

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
