import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReducedSeries

/-! # Initial zeros of the reduced exponent

The linear Frobenius series has positive order. The inert power
vanishes through degree p and the ramified square through degree
one. Scaling the first three coefficients preserves these zeros. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_initial (p F R S d C X j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (lo : Γ ⊢[PRAAx] le j p) :
    Γ ⊢[PRAAx] entry (CurveBranch.inert.reducedSeries p F R S d C X) j ≐ coeffZero p F := by
  have lin := (linear_frobenius_series p F R S d X two hp hF hR Common.one_le_two).andE₁
  have power := jet_vanish_power p F R S (succ d) _ one (succ p) lin
  have act := jet_vanish_act p F R S (succ d) C _ _ power
  exact jet_vanish_at _ _ _ _ _ _ act hj
    (lt_congr (.eqRefl _) (one_mul _).eqSymm (Common.succ_le_succ lo))

theorem reduced_initial (s : CurveBranch) (p F R S d C X j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (lo : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] entry (s.reducedSeries p F R S d C X) j ≐ coeffZero p F := by
  cases s with
  | inert => exact inert_initial _ _ _ _ _ _ _ _ hp hF hR hj (le_trans (le_of_lt lo) hp.andE₁)
  | ramified =>
    have lin := (linear_frobenius_series p F R S d X one hp hF hR (le_refl _)).andE₁
    have square := jet_vanish_mul p F R S (succ d) _ _ one one lin lin
    have act := jet_vanish_act p F R S (succ d) C _ _ square
    have two' : Γ ⊢[PRAAx] one + one ≐ two := (add_succ one zero).eqTrans (congrSucc (add_zero one))
    have z := jet_vanish_at _ _ _ _ _ _ act hj (lt_congr (.eqRefl _) two'.eqSymm lo)
    refine (half_prefix_at p F (succ d) _ (succ two) j hj).eqTrans ?_
    exact (scalar_right_congr _ _ _ z).eqTrans (scalar_zero_vec _ _ _)

#print axioms inert_initial
#print axioms reduced_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
