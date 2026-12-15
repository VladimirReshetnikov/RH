import IPRADerivations.Algebra.PolynomialWords.BinomialReduction
import IPRADerivations.Algebra.PolynomialWords.BinomialProjection

/-! # A binomial relation with an arbitrary scalar multiplier

Write X^D = p u at precision q, for any u and p dividing q.
Reducing the scalar before constructing the relation keeps it in
range and preserves the vanishing needed by the projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open MonicProjection (low_binomial lowZero)
open BinomialReduction (relation_lt)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_mul' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedRoot (q p u : PTm n) := rootOf q (rem (p*u) q)
ipra_subst weightedRoot [subst_rootOf,rem]

theorem weighted_root_lt (q p D u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (weightedRoot q p u) (pw q D) :=
  relation_lt _ _ _ hq hD

theorem weighted_root_low (q p I u : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le one q) (div : Γ ⊢[PRAAx] dvd p q) :
    Γ ⊢[PRAAx] lowZero p q I (weightedRoot q p u) := by
  have pos := Common.pos_of_one_le hp
  have mul := dvd_mul' pos u (dvd_self' pos)
  refine low_binomial _ _ _ _ hp hq div ?_ (le_of_lt (rem_lt _ _ hq))
  exact (Division.rem_rem_of_mul pos (Common.pos_of_one_le hq) (eq_of_dvd' pos div)).eqTrans mul

#print axioms weighted_root_lt
#print axioms weighted_root_low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

namespace LeanProofs.IPRA.Algebra.PolynomialWords

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
  (weightedRoot subst_weightedRoot weighted_root_lt weighted_root_low)

end LeanProofs.IPRA.Algebra.PolynomialWords
