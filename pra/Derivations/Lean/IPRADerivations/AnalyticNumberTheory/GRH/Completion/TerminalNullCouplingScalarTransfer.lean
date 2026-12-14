import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingClear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingClearScale

/-! Changing an input scalar by a multiple of p^d changes its corrected
exponential weight by a prime-integral amount. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply multiply_guard)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalSumConstants (multiply_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem clear_scalar (p D d L c : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply (natCode (pw p d)) (unitScale p D d L (natCode one))) c ≐
      multiply (natCode (pw p d)) (unitScale p D d L c) := by
  refine (multiply_associative _ _ _).eqTrans (multiply_congr (.eqRefl _) ?_)
  unfold unitScale
  exact (multiply_associative _ _ _).eqTrans ((multiply_commutative _ _).eqTrans
    ((multiply_one_right _ (multiply_guard _ _)).eqTrans (multiply_commutative _ _)))

theorem unit_scale_approximation (p D d L c c' : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hL : Γ ⊢[PRAAx] le (L + L) d) (e : Γ ⊢[PRAAx] agreesAt p d c c') :
    Γ ⊢[PRAAx] agreesAt p zero (unitScale p D d L c) (unitScale p D d L c') := by
  have paid := unit_scale_degree p D d L _ hp hD hL (VectorJet.nat_integral _ one hp)
  exact clear_agreement p d _ _ hp (agree_congr (clear_scalar _ _ _ _ _) (clear_scalar _ _ _ _ _)
    (agree_integral_factor hp paid e))

#print axioms unit_scale_approximation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
