import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceActual

/-! A scaled coordinate at precision p^t stores exactly the raw
coordinate at precision p^(t-f) above f zero digits. No primality is required
for this arithmetic step. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted_remainder (c d x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] rem (c*x) (c*d) ≐ c * rem x d := by
  have split := div_mod_at (x := x) (Common.pos_of_one_le hd)
  have pos := Common.pos_of_one_le (Common.one_le_mul c d hc hd)
  refine (div_mod_unique_at (q := quo x d) pos ?_ (Order.mul_lt_mul_left hc split.andE₂)).andE₂
  exact (congrMul (.eqRefl _) split.andE₁).eqTrans (by ipra_ring)

theorem retained_digits (p f t x : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hf : Γ ⊢[PRAAx] le f t) :
    Γ ⊢[PRAAx] rem (pw p f*x) (pw p t) ≐ pw p f * rem x (pw p (monus t f)) := by
  have e := (congrAp2 powF (eq_add_of_le hf) (.eqRefl p)).eqTrans (pw_add _ _ _)
  exact (congrAp2 remF (.eqRefl _) e).eqTrans
    (shifted_remainder _ _ _ (pw_one_le hp _) (pw_one_le hp _))

theorem read_digits (p f t x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hf : Γ ⊢[PRAAx] le f t)
    (eq : Γ ⊢[PRAAx] y ≐ rem (pw p f*x) (pw p t)) :
    Γ ⊢[PRAAx] quo y (pw p f) ≐ rem x (pw p (monus t f)) := by
  have pos := pw_one_le hp f
  have e := eq.eqTrans (retained_digits _ _ _ _ hp hf)
  exact (div_mod_unique_at (Common.pos_of_one_le pos)
    (e.eqTrans (add_zero _).eqSymm) pos).andE₁

#print axioms shifted_remainder
#print axioms retained_digits
#print axioms read_digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
