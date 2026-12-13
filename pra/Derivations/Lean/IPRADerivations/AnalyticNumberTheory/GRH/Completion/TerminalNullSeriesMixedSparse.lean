import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedSupport

/-! A local test using no gamma valuations. Spend a low-grade unit
or use the missing partner degrees to extract p. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalGaussianEmbedding (scalarZero)
open Primes (prime)
open Valuation (val)
open TerminalFillingKronecker (labelRange)
open private label_at from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSelected
variable {n : ℕ} {Γ : List (Fm PTm n)}

def supportBudget (p V D I g z e X h k : PTm n) :=
  (le one z ⋏ val p z ≐ zero ⋏ le g (V*I)) ⋎ (oneBudget p V D I g z ⋏ noPartner p e X h k)

theorem support_budget (p V D I g z N X Q c E A B r F m b k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] routes A B Q r)
    (hf : Γ ⊢[PRAAx] labelRange F m r) (hx : Γ ⊢[PRAAx] integralVariables p N X (Q*c))
    (h0 : Γ ⊢[PRAAx] noConstants X (Q*c))
    (hb : Γ ⊢[PRAAx] lt b m) (hk : Γ ⊢[PRAAx] lt k (succ N))
    (nz : Γ ⊢[PRAAx] neg (tableItem (chosenGamma p N X Q c E A F m) b k ≐ scalarZero))
    (test : Γ ⊢[PRAAx] supportBudget p V D I g z (entry E (entry F b)) X (Q*c) k) :
    Γ ⊢[PRAAx] weightedBudget p V D I g z (tableItem (chosenGamma p N X Q c E A F m) b k) := by
  ipra_cases test as [u,s] with [hp,f,hf,hx,h0,hb,hk,nz]
  · have v := u.andE₂.andE₁
    refine .andI u.andE₁ (.andI (le_congr v.eqSymm (.eqRefl _) (zero_le _)) ?_)
    exact le_congr ((congrAdd (.eqRefl _) (congrMul (.eqRefl _) v)).eqTrans
      ((congrAdd (.eqRefl _) (mul_zero _)).eqTrans (add_zero _))).eqSymm
      (.eqRefl _) (le_trans u.andE₂.andE₂ (le_add_right _ _))
  have t := (route_at _ _ _ _ _ f (label_at _ _ _ _ hf hb)).andE₁
  have a := pure_of_no_partner _ _ _ _ _ _ _ _ _ hp t h0 (Common.le_of_lt_succ hk) s.andE₂
  have div := chosen_clears p N X Q c E A B r F m b k hp f hf hx hb hk a
  exact budget_of_clears _ _ _ _ _ _ _ hp (gamma_item_well_formed p N X Q c E A F m b k hb hk) nz
    div s.andE₁

#print axioms support_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
