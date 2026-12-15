import IPRADerivations.Algebra.FiniteSeries.IntegralTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitAction
import IPRADerivations.Algebra.FiniteSeries.TwistQuotientFactor

/-! # Integral twist from a factor of the rescaled series

If the rescaled series is a power times a factor whose coefficient
at i is divisible by p^i, then the same divisibility holds for the
twist quotient. Reduce the exponent of the original series by its
period before using the dilation of the factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_twist_of_factor (p k F R S d e z g Y m P : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hk : Γ ⊢[PRAAx] le d k)
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S z (pred (pw p e)))
    (fixed : let q := pw p k
      Γ ⊢[PRAAx] jetMul q F R S (succ d) Y (jetUnit q F R S (succ d)) ≐ Y)
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit (pw p k) F R S)
    (inv : Γ ⊢[PRAAx] rem (twistExponent p k d g * m) (pw (pw p k) (succ d)) ≐ one)
    (factor : let q := pw p k
      Γ ⊢[PRAAx] jetRescale q F R S (succ d) z Y ≐
        jetMul q F R S (succ d) (jetPower q F R S (succ d) Y m) P)
    (norm : Γ ⊢[PRAAx] jetScale (pw p k) F (succ d) one P ≐ P)
    (div : Γ ⊢[PRAAx] indexDivisible p F (succ d) P) :
    Γ ⊢[PRAAx] integralTwist p k F R S d e z g Y := by
  have lift := jet_dilation_quotient _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) norm div
  have eq := twist_quotient_of_dilation _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR fixed init inv factor lift
  refine .andI gen ?_
  ipra_rw [eq] using [subst_indexDivisible]
  exact index_divisible_dilation _ _ _ _ _ hp hk

#print axioms integral_twist_of_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
