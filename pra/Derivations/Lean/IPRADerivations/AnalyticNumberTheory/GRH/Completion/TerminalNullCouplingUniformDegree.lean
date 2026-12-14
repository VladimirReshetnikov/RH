import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingUniform

/-! Each coupling contributes at least two degrees. Those two places per block
cover both the prime power and the factorial valuation, leaving the unused
degree for the common credit. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.KummerDigits (legendre_sum)
open Primes (prime)
open Valuation (val)
open TerminalJetExponential (divisor divisor_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divisor_cost_double (p L : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (val p (divisor p L)) (L + L) := by
  ipra_rw [divisor_value p L hp]
  apply add_le_add_left L
  have low := Common.one_le_monus_of_lt _ _ hp.andE₁
  refine le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ low)) ?_
  exact le_congr (.eqRefl _) (legendre_sum hp L) (le_add_left _ _)

theorem scale_loss_degree (p D d L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hL : Γ ⊢[PRAAx] le (L + L) d) :
    Γ ⊢[PRAAx] le (scaleLoss p D d L) d := by
  have low : Γ ⊢[PRAAx] le (L + L) ((p+one)*L) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right L (le_trans hp.andE₁ (le_add_right _ _)))
  have gap := Order.monus_le_of_le_add
    (le_trans (Common.le_add_monus d (L + L)) (add_le_add_right _ low))
  have credit := le_trans (Division.quo_le_self (Common.pos_of_one_le hD)) gap
  refine le_trans (Common.monus_le_self _ _) ?_
  exact le_congr (add_comm _ _) (eq_add_of_le hL).eqSymm
    (Common.add_le_add (divisor_cost_double _ _ hp) credit)

theorem network_loss_degree (a : FamilyNetwork n) (b D d A J L R : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] le (networkDegree a b A J L R) d) :
    Γ ⊢[PRAAx] le (scaleLoss a.p D d L) d :=
  scale_loss_degree _ _ _ _ hp hD
    (coupling_length_double a.p d (chosenExponents a.edges A L) J L hp (le_trans (le_add_right _ _) hd))

#print axioms divisor_cost_double
#print axioms scale_loss_degree
#print axioms network_loss_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
