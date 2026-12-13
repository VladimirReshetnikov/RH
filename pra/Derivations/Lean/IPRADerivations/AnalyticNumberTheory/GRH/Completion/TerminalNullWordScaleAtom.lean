import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffAll

/-! A coupling factor records its edge, site, row, basis coordinate and encoded output label. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorAtom (e s r l j : PTm n) := pairT (pairT e s) (pairT (pairT r l) j)
def atomE (z : PTm n) := fstT (fstT z)
def atomS (z : PTm n) := sndT (fstT z)
def atomR (z : PTm n) := fstT (fstT (sndT z))
def atomL (z : PTm n) := sndT (fstT (sndT z))
def atomJ (z : PTm n) := sndT (sndT z)

ipra_subst factorAtom
ipra_subst atomE
ipra_subst atomS
ipra_subst atomR
ipra_subst atomL
ipra_subst atomJ

theorem factor_atom_at (e s r l j : PTm n) :
    let z := factorAtom e s r l j
    Γ ⊢[PRAAx] atomE z ≐ e ⋏ atomS z ≐ s ⋏ atomR z ≐ r ⋏ atomL z ≐ l ⋏ atomJ z ≐ j := by
  intro z
  have a := fst_pair (Γ := Γ) (pairT e s) (pairT (pairT r l) j)
  have b := snd_pair (Γ := Γ) (pairT e s) (pairT (pairT r l) j)
  exact .andI a.fstE (.andI a.sndE (.andI b.fstE.fstE (.andI b.fstE.sndE b.sndE)))

def atomLabel : PTm 2 := atomJ (var 0)
def atomDegree : PTm 2 := succ (pw (fstT (var 1)) (entry (sndT (var 1)) (atomE (var 0))))
def atomCharge : PTm 2 :=
  let d := fstT (var 1)
  let N := fstT (sndT (var 1))
  let C := sndT (sndT (var 1))
  TerminalJetChain.charge C (degreeCounts (succ d) (atomJ (var 0)) N) N

theorem atom_label_at (z : PTm n) : Γ ⊢[PRAAx] inst2 atomLabel z zero ≐ atomJ z := by
  ipra_eval [atomLabel,subst_atomJ]

theorem atom_degree_at (p E z : PTm n) :
    Γ ⊢[PRAAx] inst2 atomDegree z (pairT p E) ≐ succ (pw p (entry E (atomE z))) := by
  ipra_eval [atomDegree,subst_entry,subst_atomE]

theorem atom_charge_at (d N C z : PTm n) :
    Γ ⊢[PRAAx] inst2 atomCharge z (pairT d (pairT N C)) ≐
      TerminalJetChain.charge C (degreeCounts (succ d) (atomJ z) N) N := by
  ipra_eval [atomCharge,TerminalJetChain.subst_charge,subst_degreeCounts,subst_atomJ]

#print axioms factor_atom_at
#print axioms atom_label_at
#print axioms atom_degree_at
#print axioms atom_charge_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
