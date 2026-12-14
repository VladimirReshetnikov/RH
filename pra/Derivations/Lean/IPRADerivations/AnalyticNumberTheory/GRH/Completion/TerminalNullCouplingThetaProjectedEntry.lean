import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.Algebra.FiniteSeries.EvaluationEntry

/-! # Testing projected equality one packed position at a time

Each input is evaluated on its own linear form. At address i only
the degree of the block containing i contributes on either side.
The comparison uses projection after the two coefficient products.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projectedEntries (f : PTm 2) (p I q D R S F r t d L Z B x E : PTm n) :=
  let N := wordLength (Syn.shift d) (Syn.shift L)
  let j := quo (var 0) (FiniteSeries.wordBlock (Syn.shift d) (Syn.shift L))
  let project := scalarVector (Syn.shift p) (Syn.shift I) one
  Fm.all (lt (var 0) N ⟶
    project (coeffMul (Syn.shift q) (Syn.shift D) (Syn.shift R) (Syn.shift S)
      (inst2 f j (Syn.shift x)) (entry (jetPower (Syn.shift q) (Syn.shift D)
        (Syn.shift R) (Syn.shift S) N (Syn.shift Z) j) (var 0))) ≐
    project (coeffMul (Syn.shift p) (Syn.shift F) (Syn.shift r) (Syn.shift t)
      (entry (Syn.shift E) j) (entry (jetPower (Syn.shift p) (Syn.shift F)
        (Syn.shift r) (Syn.shift t) N (Syn.shift B) j) (var 0))))
ipra_subst projectedEntries [Syn.subst_shift,Syn.shift_subst,subst_wordLength,FiniteSeries.subst_wordBlock,
  subst_scalarVector,subst_coeffMul,subst_inst2,subst_entry,subst_jetPower,quo]

private theorem project_entry_eq (p I : PTm n) {N A i X : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (eq : Γ ⊢[PRAAx] entry A i ≐ X) :
    Γ ⊢[PRAAx] entry (projectJet p I N A) i ≐ scalarVector p I one X :=
  (project_jet_at _ _ _ _ _ hi).eqTrans (scalar_right_congr _ _ _ eq)

theorem projection_of_entries (f : PTm 2) (p I q D R S F r t d L Z B x E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hr : Γ ⊢[PRAAx] lt r (pw p F))
    (suppZ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q D (wordLength d L) Z)
    (homZ : Γ ⊢[PRAAx] wordHomogeneous q D d L one Z)
    (suppB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) p F (wordLength d L) B)
    (homB : Γ ⊢[PRAAx] wordHomogeneous p F d L one B)
    (rows : Γ ⊢[PRAAx] projectedEntries f p I q D R S F r t d L Z B x E) :
    let N := wordLength d L
    Γ ⊢[PRAAx] projectJet p I N (taylorAt f q D R S N (succ d) Z x) ≐
      projectJet p I N (evalJet p F r t d N B E) := by
  dsimp only
  unfold projectedEntries at rows
  refine sequence_eq_of_entries (jetMapBody projectBody) (jetMapBody projectBody) (wordLength d L) _ _ ?_
  ipra_enter [hi] with [hq,hD,hR,hp,hF,hr,suppZ,homZ,suppB,homB] using [subst_projectJet,subst_sequence,
    subst_taylorAt,subst_evalJet,subst_wordLength,subst_jetSupport,subst_wordHomogeneous,pw]
  ipra_scope i sh Δ shifting [p,I,q,D,R,S,F,r,t,d,L,Z,B,x,E]
  have zrow := project_entry_eq p' I' hi
    (taylor_at_linear_entry f q' D' R' S' d' L' Z' x' i hq hD hR suppZ homZ hi)
  have brow := project_entry_eq p' I' hi
    (eval_jet_linear_entry p' F' r' t' d' L' B' E' i hp hF hr suppB homB hi)
  exact zrow.eqTrans ((rows.allOpen.wk.impE hi).eqTrans brow.eqSymm)

theorem entries_of_projection (f : PTm 2) (p I q D R S F r t d L Z B x E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hr : Γ ⊢[PRAAx] lt r (pw p F))
    (suppZ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q D (wordLength d L) Z)
    (homZ : Γ ⊢[PRAAx] wordHomogeneous q D d L one Z)
    (suppB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) p F (wordLength d L) B)
    (homB : Γ ⊢[PRAAx] wordHomogeneous p F d L one B)
    (eq : Γ ⊢[PRAAx] projectJet p I (wordLength d L)
      (taylorAt f q D R S (wordLength d L) (succ d) Z x) ≐
        projectJet p I (wordLength d L) (evalJet p F r t d (wordLength d L) B E)) :
    Γ ⊢[PRAAx] projectedEntries f p I q D R S F r t d L Z B x E := by
  unfold projectedEntries
  ipra_enter [hi] with [hq,hD,hR,hp,hF,hr,suppZ,homZ,suppB,homB,eq] using [subst_projectJet,
    subst_taylorAt,subst_evalJet,subst_wordLength,subst_jetSupport,subst_wordHomogeneous,pw]
  ipra_scope i sh Δ shifting [p,I,q,D,R,S,F,r,t,d,L,Z,B,x,E]
  have zrow := project_entry_eq p' I' hi
    (taylor_at_linear_entry f q' D' R' S' d' L' Z' x' i hq hD hR suppZ homZ hi)
  have brow := project_entry_eq p' I' hi
    (eval_jet_linear_entry p' F' r' t' d' L' B' E' i hp hF hr suppB homB hi)
  exact zrow.eqSymm.eqTrans ((entry_congr eq (.eqRefl i)).eqTrans brow)

#print axioms subst_projectedEntries
#print axioms projection_of_entries
#print axioms entries_of_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
