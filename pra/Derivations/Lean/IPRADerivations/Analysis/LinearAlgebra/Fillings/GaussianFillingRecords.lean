import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDiagramRows
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics

/-! Pair any two sequences of square matrices for the action on
products of minors. Only the dimensions and heights come from the
diagram. The two selections can vary independently. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open GaussianRationalMatrixFiniteSums (scalarData scalarFields subst_scalarFields scalar_fields_at)
open TerminalFillingProductAction (columnData subst_columnData dimension height subst_dimension subst_height
  sameColumnShape fillingValid columnValid selection_transport retainedFillingCount subst_retainedFillingCount)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at
  decodedFilling subst_decodedFilling decoded_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pack (D A B P Q k : PTm n) :=
  columnData (entry A k) (entry B k) (entry P k) (entry Q k)
    (dimension (entry D k)) (height (entry D k))

ipra_subst pack

private def body : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  pack (fstT x) (fstT (sndT x)) (sndT (sndT x)) (fstT y) (sndT y) (var 0)

def records (D A B P Q d : PTm n) :=
  sequence body d (pairT (pairT D (pairT A B)) (pairT P Q))

ipra_subst records

variable (D A B P Q : PTm n) {d k : PTm n}

theorem record_at (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (records D A B P Q d) k ≐ pack D A B P Q k := by
  refine (sequence_decode body (x := pairT (pairT D (pairT A B)) (pairT P Q)) hk).eqTrans ?_
  ipra_eval [body,subst_pack]

theorem field_at (i : Fin 4) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] scalarFields (fstT (entry (records D A B P Q d) k)) i ≐
      ![entry A k,entry B k,entry P k,entry Q k] i := by
  have e := (congrFst (record_at D A B P Q hk)).eqTrans
    (fst_pair (scalarData (entry A k) (entry B k) (entry P k) (entry Q k))
      (pairT (dimension (entry D k)) (height (entry D k))))
  refine Prf.eqTrans ?_ (scalar_fields_at _ _ _ _ i)
  ipra_congr (scalarFields (var 0) i : PTm 1) with [e] using [subst_scalarFields]

theorem shape_at (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] sndT (entry (records D A B P Q d) k) ≐
      pairT (dimension (entry D k)) (height (entry D k)) :=
  (congrSnd (record_at D A B P Q hk)).eqTrans (snd_pair _ _)

theorem shape (d : PTm n) :
    Γ ⊢[PRAAx] sameColumnShape (records D A B P Q d) D d := by
  unfold sameColumnShape
  ipra_enter [hk] using [subst_records,subst_dimension,subst_height,subst_entry]
  have s := shape_at (Syn.shift D) (Syn.shift A) (Syn.shift B) (Syn.shift P) (Syn.shift Q) hk
  exact .andI s.fstE s.sndE

theorem valid (hp : Γ ⊢[PRAAx] diagramRowValid D P d)
    (hq : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    Γ ⊢[PRAAx] fillingValid (records D A B P Q d) d := by
  unfold fillingValid
  ipra_enter [hk] with [hp,hq] using [subst_records,subst_entry,subst_diagramRowValid,
    TerminalFillingProductAction.subst_columnValid]
  ipra_scope k sh Δ shifting [D,A,B,P,Q]
  have h := shape_at D' A' B' P' Q' hk
  exact .andI (selection_transport (field_at D' A' B' P' Q' 2 hk) h.sndE h.fstE
      (diagram_row_at _ _ _ _ hp hk))
    (selection_transport (field_at D' A' B' P' Q' 3 hk) h.sndE h.fstE
      (diagram_row_at _ _ _ _ hq hk))

#print axioms shape
#print axioms valid

end LeanProofs.IPRA.Analysis.GaussianFillingAction
