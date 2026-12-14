import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingAtom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductSum

/-! Read the selected sparse term and lift coordinate at each occurrence, retaining the edge fixed for its entire block. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def choiceCell : PTm 2 :=
  let size := fstT (var 1)
  let row := sndT (var 1)
  let data := sndT row
  readAtom (fstT size) (sndT size) (fstT row) (entry (fstT data) (var 0))
    (entry (sndT data) (var 0))

def choiceRow : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let data := sndT y
  sequence choiceCell (pw (fstT (fstT x)) (entry (sndT (fstT x)) (var 0)))
    (pairT (sndT x) (pairT (entry (fstT y) (var 0))
      (pairT (entry (fstT data) (var 0)) (entry (sndT data) (var 0)))))

def termChoices (p b W A J U R L : PTm n) :=
  sequence choiceRow L (pairT (pairT (pairT p J) (pairT b W)) (pairT A (pairT U R)))
ipra_subst termChoices

theorem choices_row (p b W A J U R L i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (termChoices p b W A J U R L) i ≐
      sequence choiceCell (pw p (entry J i))
        (pairT (pairT b W) (pairT (entry A i) (pairT (entry U i) (entry R i)))) := by
  refine (sequence_decode choiceRow hi).eqTrans ?_
  ipra_eval [choiceRow,subst_sequence,subst_entry]

theorem choices_at (p b W A J U R L i v : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] occurrence (termChoices p b W A J U R L) i v ≐
      readAtom b W (entry A i) (occurrence U i v) (occurrence R i v) := by
  refine (entry_congr (choices_row _ _ _ _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans
    ((sequence_decode choiceCell hv).eqTrans ?_)
  ipra_eval [choiceCell,occurrence,subst_readAtom,subst_entry]

theorem choices_edge (p b W A J U R L i v : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] atomE (occurrence (termChoices p b W A J U R L) i v) ≐ entry A i :=
  (choices_at _ _ _ _ _ _ _ _ _ _ hi hv).fstE.fstE

#print axioms choices_row
#print axioms choices_at
#print axioms choices_edge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
