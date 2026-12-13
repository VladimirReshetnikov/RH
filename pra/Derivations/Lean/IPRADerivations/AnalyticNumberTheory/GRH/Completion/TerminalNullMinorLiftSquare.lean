import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftKernelData

/-! Separate the common kernel from the product of site evaluations. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

theorem square_at (d D B v m Q w u : PTm n) :
    Γ ⊢[PRAAx] inst3 square w u (fullData d D B v m Q) ≐
      qmul (inst3 factorBody w u d) (choiceProduct valueBody m Q u (right D B v)) := by
  let t := fullData d D B v m Q
  have e : inst3 square w u t = qmul (inst3 factorBody w u (fstT t))
      (choiceProduct valueBody (fstT (sndT (sndT t))) (sndT (sndT (sndT t))) u (fstT (sndT t))) := by
    unfold inst3
    simp only [square,subst_qmul,subst_inst3,subst_choiceProduct,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    rfl
  rw [e]
  have a := snd_pair (Γ := Γ) d (pairT (right D B v) (pairT m Q))
  have b := a.sndE
  exact qmul_congr (congrInst3 _ (.eqRefl _) (.eqRefl _) (fst_pair _ _))
    (GaussianRationalTupleExpansion.choice_product_congr _
      b.fstE b.sndE (.eqRefl _)
      a.fstE)

#print axioms square_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
