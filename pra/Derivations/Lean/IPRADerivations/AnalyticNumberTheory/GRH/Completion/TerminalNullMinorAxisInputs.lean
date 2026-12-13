import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisPrefix

/-! Pack independently sized substitutions at the different sites of a family network. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inputs (X E G C m Q N S V : PTm n) :=
  pairT X (pairT (pairT (pairT E G) (pairT C m)) (pairT (pairT Q N) (pairT S V)))
ipra_subst inputs

def xField (t : PTm n) := fstT t
def eField (t : PTm n) := fstT (fstT (fstT (sndT t)))
def gField (t : PTm n) := sndT (fstT (fstT (sndT t)))
def cField (t : PTm n) := fstT (sndT (fstT (sndT t)))
def mField (t : PTm n) := sndT (sndT (fstT (sndT t)))
def qField (t : PTm n) := fstT (fstT (sndT (sndT t)))
def nField (t : PTm n) := sndT (fstT (sndT (sndT t)))
def sField (t : PTm n) := fstT (sndT (sndT (sndT t)))
def vField (t : PTm n) := sndT (sndT (sndT (sndT t)))

ipra_subst xField
ipra_subst eField
ipra_subst gField
ipra_subst cField
ipra_subst mField
ipra_subst qField
ipra_subst nField
ipra_subst sField
ipra_subst vField

theorem fields_at (X E G C m Q N S V : PTm n) :
    let t := inputs X E G C m Q N S V
    Γ ⊢[PRAAx] xField t ≐ X ⋏ eField t ≐ E ⋏ gField t ≐ G ⋏ cField t ≐ C ⋏
      mField t ≐ m ⋏ qField t ≐ Q ⋏ nField t ≐ N ⋏ sField t ≐ S ⋏ vField t ≐ V := by
  let a := pairT (pairT E G) (pairT C m)
  let b := pairT (pairT Q N) (pairT S V)
  have h := snd_pair (Γ := Γ) X (pairT a b)
  have p := h.fstE
  have q := h.sndE
  exact .andI (fst_pair X (pairT a b)) (.andI p.fstE.fstE (.andI p.fstE.sndE
    (.andI p.sndE.fstE (.andI p.sndE.sndE (.andI q.fstE.fstE (.andI q.fstE.sndE
      (.andI q.sndE.fstE q.sndE.sndE)))))))

#print axioms fields_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
