import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftKernelData

/-! Evaluate both factors of the transform at a pair of indices. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tupleBody tupleData tuple_body_at subst_tupleData
  rowProduct subst_rowProduct tupleSum expansion_total)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_at (p F S H Q A l J c U w u : PTm n) :
    Γ ⊢[PRAAx] inst3 factorBody w u (fixedData p F S H Q A l J c U) ≐
      qmul (basis p F S H Q A l w) (choiceProduct scalarBody (succ U) Q u (left p J c F w U)) := by
  simp only [inst3, factorBody, fixedData, subst_qmul, subst_basis, subst_choiceProduct, subst_left,
    PTm.subst_succ, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  let t := pairT (pairT p F) (pairT S H)
  let r := pairT (pairT Q A) (pairT (pairT l J) (pairT c U))
  have a := fst_pair (Γ := Γ) t r
  have b := snd_pair (Γ := Γ) t r
  refine qmul_congr ?_ ?_
  · ipra_congr (basis (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [a.fstE.fstE,a.fstE.sndE,a.sndE.fstE,a.sndE.sndE,b.fstE.fstE,b.fstE.sndE,
        b.sndE.fstE.fstE,.eqRefl w] using [subst_basis]
  · refine GaussianRationalTupleExpansion.choice_product_congr _ (congrSucc b.sndE.sndE.sndE)
      b.fstE.fstE (.eqRefl u) ?_
    ipra_congr (left (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [a.fstE.fstE,b.sndE.fstE.sndE,b.sndE.sndE.fstE,a.fstE.sndE,.eqRefl w,
        b.sndE.sndE.sndE] using [subst_left]

#print axioms factor_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
