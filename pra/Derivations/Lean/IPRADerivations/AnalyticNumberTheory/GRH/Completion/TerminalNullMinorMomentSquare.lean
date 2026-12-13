import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentChoice

/-! Order the two summation indices as coordinate word, grid tuple.
All columns use the original transform, independently of the monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tuple_body_at rowProduct expansion_total)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frame (d m Q b e : PTm n) := pairT d (pairT (pairT m Q) (pairT b e))
ipra_subst frame

def square : PTm 3 :=
  let x := sndT (var 2)
  qmul (inst3 MinorLift.factorBody (var 0) (var 1) (fstT (var 2)))
    (choiceProduct node (fstT (fstT x)) (sndT (fstT x)) (var 1) (sndT x))

theorem square_at (d m Q b e w u : PTm n) :
    Γ ⊢[PRAAx] inst3 square w u (frame d m Q b e) ≐
      qmul (inst3 MinorLift.factorBody w u d) (choiceProduct node m Q u (pairT b e)) := by
  let t := frame d m Q b e
  have h : inst3 square w u t = qmul (inst3 MinorLift.factorBody w u (fstT t))
      (choiceProduct node (fstT (fstT (sndT t))) (sndT (fstT (sndT t))) u (sndT (sndT t))) := by
    unfold inst3
    simp only [square,subst_qmul,subst_inst3,subst_choiceProduct,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    rfl
  rw [h]
  have a := snd_pair (Γ := Γ) d (pairT (pairT m Q) (pairT b e))
  exact qmul_congr (congrInst3 _ (.eqRefl _) (.eqRefl _) (fst_pair _ _))
    (GaussianRationalTupleExpansion.choice_product_congr _ a.fstE.fstE a.fstE.sndE (.eqRefl _) a.sndE)

#print axioms square_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
