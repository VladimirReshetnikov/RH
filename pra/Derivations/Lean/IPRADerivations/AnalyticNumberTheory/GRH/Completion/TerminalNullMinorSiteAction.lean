import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullStraightProduct

/-! Act on a source diagram by arbitrary left matrices, with the original right matrix evaluated at z.
Both the dimension and the two selections can vary with the column. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarData scalarFields subst_scalarData subst_scalarFields scalar_fields_at)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable)
open TerminalFillingProductAction (columnData subst_columnData columnValid subst_columnValid fillingValid
  subst_fillingValid dimension subst_dimension height subst_height valid_at selection_transport
  sameColumnShape retainedFillingCount subst_retainedFillingCount retained_count_of_shape)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightMatrix (c b z : PTm n) :=
  scalarTable (scalarFields (fstT c) 0) b (dimension c) z
ipra_subst rightMatrix

def actionRecord (A c b z : PTm n) :=
  TerminalFillingProductAction.columnData A (rightMatrix c b z) (scalarFields (fstT c) 2) (scalarFields (fstT c) 3)
    (dimension c) (height c)
ipra_subst actionRecord [TerminalFillingProductAction.subst_columnData]

def actionBody : PTm 2 :=
  let i := var 0
  let a := fstT (var 1)
  let p := sndT (var 1)
  actionRecord (entry (fstT a) i) (entry (sndT a) i) (fstT p) (sndT p)

def action (X D b d z : PTm n) :=
  sequence actionBody d (pairT (pairT X D) (pairT b z))
ipra_subst action

theorem action_at (X D b d z j : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (action X D b d z) j ≐ actionRecord (entry X j) (entry D j) b z := by
  refine (sequence_decode actionBody hj).eqTrans ?_
  simp only [inst2,actionBody,subst_actionRecord,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT X D) (pairT b z)
  have p := snd_pair (Γ := Γ) (pairT X D) (pairT b z)
  ipra_congr (actionRecord (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [entry_congr a.fstE (.eqRefl j),entry_congr a.sndE (.eqRefl j),p.fstE,p.sndE]
    using [subst_actionRecord]

theorem field_at (X D b d z j : PTm n) (k : Fin 4) (hj : Γ ⊢[PRAAx] lt j d) :
    let c := entry D j
    Γ ⊢[PRAAx] scalarFields (fstT (entry (action X D b d z) j)) k ≐
      ![entry X j,rightMatrix c b z,scalarFields (fstT c) 2,scalarFields (fstT c) 3] k := by
  intro c
  have e := (congrFst (action_at X D b d z j hj)).eqTrans
    (fst_pair (scalarData (entry X j) (rightMatrix c b z) (scalarFields (fstT c) 2)
      (scalarFields (fstT c) 3)) (pairT (dimension c) (height c)))
  refine Prf.eqTrans ?_ (scalar_fields_at (entry X j) (rightMatrix c b z)
    (scalarFields (fstT c) 2) (scalarFields (fstT c) 3) k)
  ipra_congr (scalarFields (var 0) k : PTm 1) with [e] using [subst_scalarFields]

theorem size_at (X D b d z j : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] sndT (entry (action X D b d z) j) ≐
      pairT (dimension (entry D j)) (height (entry D j)) :=
  (congrSnd (action_at _ _ _ _ _ _ hj)).eqTrans (snd_pair _ _)

#print axioms action_at
#print axioms field_at
#print axioms size_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
