import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridResidue

/-! Evaluate the polynomial with the indicated coefficient list at a power of p. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq eq_add_quo_of_rem_eq
  rem_of_balanced_add rem_mul_right_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def monomial (f : PTm 2) : PTm 2 :=
  inst2 f (var 0) (sndT (var 1)) * pw (fstT (var 1)) (var 0)

def value (f : PTm 2) (N x z : PTm n) := ap2 (sumF (monomial f)) N (pairT z x)
ipra_subst value []

theorem monomial_at (f : PTm 2) (p t x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (monomial f) j (pairT (pw p t) x) ≐ inst2 f j x * pw p (t*j) := by
  refine Prf.eqTrans (t := inst2 f j x * pw (pw p t) j) ?_
    (congrMul (.eqRefl _) (pw_pow _ _ _))
  ipra_eval [monomial]
  exact congrMul (congrInst2 f (.eqRefl j) (snd_pair _ _)) (.eqRefl _)

theorem higher (p t i j a b : PTm n) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (h : Γ ⊢[PRAAx] lt i j) : Γ ⊢[PRAAx]
    rem (a * pw p (t*j)) (pw p (t * succ i)) ≐ rem (b * pw p (t*j)) (pw p (t * succ i)) :=
  lower hp (mul_le_mul_left t h)
    (rem_eq_of_eq (Common.pos_pw hp _) (k₁ := b) (k₂ := a) (by ipra_ring))

#print axioms monomial_at
#print axioms higher

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
