import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourcePrecision

/-! Recover the retained raw digits and transport a nonzero
coordinate to the actual charged slot filling. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open MinorSource (records)
open MinorAxis (setup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

theorem recover_raw (H W E V G C m b x l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C m a.Q b) a.records a.Q)
    (hl : Γ ⊢[PRAAx] lt l a.degree)
    (hf : Γ ⊢[PRAAx] le (MinorBudget.total MinorBudget.chargeBody a.records W V a.Q) (succ H)) :
    let T := records a.records E V G C m a.Q b
    let f := MinorBudget.total MinorBudget.chargeBody a.records W V a.Q
    Γ ⊢[PRAAx] quo (entry (slotValue a H W T b x) l) (pw a.p f) ≐
      rem (entry (rawValue a H T b x) l) (pw a.p (monus (succ H) f)) :=
  read_digits _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) hf
    (record_coordinate a H W E V G C m b x l hp hb shape hl)

theorem retain_live (H W E V G C m b x l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C m a.Q b) a.records a.Q)
    (hl : Γ ⊢[PRAAx] lt l a.degree)
    (hf : Γ ⊢[PRAAx] le (MinorBudget.total MinorBudget.chargeBody a.records W V a.Q) (succ H)) :
    let T := records a.records E V G C m a.Q b
    let f := MinorBudget.total MinorBudget.chargeBody a.records W V a.Q
    Γ ⊢[PRAAx] le one (rem (entry (rawValue a H T b x) l) (pw a.p (monus (succ H) f))) ⟶
      le one (entry (slotValue a H W T b x) l) := by
  intro T f
  have pos := le_trans Common.one_le_two hp.andE₁
  have e := (record_coordinate a H W E V G C m b x l hp hb shape hl).eqTrans
    (retained_digits a.p f (succ H) _ pos hf)
  exact .impI (le_congr (.eqRefl one) e.wk.eqSymm (Common.one_le_mul _ _ (pw_one_le pos.wk f) .hyp0))

#print axioms recover_raw
#print axioms retain_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
