import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftGridData

/-! Read the entries on the two independent axes of the product. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open ImageReadout (inverse subst_inverse)
open MinorSite (polynomial subst_polynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_at (p J c F w U s u : PTm n) :
    Γ ⊢[PRAAx] inst3 scalarBody s u (left p J c F w U) ≐
      kernel (siteWeight p J c s) (digit F w s) U u := by
  simp only [inst3,scalarBody,left,subst_kernel,subst_siteWeight,subst_digit,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    subst_fstT,subst_sndT,Matrix.head_cons,Matrix.tail_cons]
  let x := pairT (pairT p J) (pairT c F)
  have a := (fst_pair (Γ := Γ) x (pairT w U)).fstE
  have d := (fst_pair (Γ := Γ) x (pairT w U)).sndE
  have e := snd_pair (Γ := Γ) x (pairT w U)
  ipra_congr (kernel (siteWeight (var 0) (var 1) (var 2) (var 3))
    (digit (var 4) (var 5) (var 3)) (var 6) (var 7) : PTm 8)
    with [a.fstE,a.sndE,d.fstE,.eqRefl s,d.sndE,e.fstE,e.sndE,.eqRefl u]
    using [subst_kernel,subst_siteWeight,subst_digit]

theorem value_at (D B v s u : PTm n) :
    Γ ⊢[PRAAx] inst3 valueBody s u (right D B v) ≐
      evaluate (MinorSite.polynomial D s (digit B v s)) (gridPoint u) := by
  ipra_eval [valueBody,right,subst_evaluate,MinorSite.subst_polynomial,subst_digit,subst_gridPoint]

theorem combined_at (a b s u : PTm n) :
    Γ ⊢[PRAAx] inst3 combinedBody s u (pairT a b) ≐
      qmul (inst3 scalarBody s u a) (inst3 valueBody s u b) := by
  have h : inst3 combinedBody s u (pairT a b) =
      qmul (inst3 scalarBody s u (fstT (pairT a b))) (inst3 valueBody s u (sndT (pairT a b))) := by
    unfold inst3
    simp only [combinedBody,subst_qmul,subst_inst3,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    rfl
  rw [h]
  exact qmul_congr (congrInst3 _ (.eqRefl _) (.eqRefl _) (fst_pair a b))
    (congrInst3 _ (.eqRefl _) (.eqRefl _) (snd_pair a b))

#print axioms scalar_at
#print axioms value_at
#print axioms combined_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
