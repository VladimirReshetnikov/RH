import IPRADerivations.Algebra.FiniteSeries.RationalTrace
import IPRADerivations.Algebra.FiniteSeries.RationalRootFold

/-! # Reading the rational trace at a specified degree -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_entry_of_agreement (p k F R S X i x a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p i)) x))
    (hb : Γ ⊢[PRAAx] agreesAt p k (multiply (natCode (pw p i)) x) (natCode b))
    (ha : Γ ⊢[PRAAx] a ≐ coeffScale (pw p k) F b (coeffPower (pw p k) F R S X i)) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i x a := by
  have eq := agree_chain hp (reverse_agreement hp hb) (scalar_residue p k _ hp hx)
  exact .andI hx (ha.eqTrans (coeff_scale_residue _ _ _ _ _
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) k) (residues hp (q_agree_embed hp eq))))

theorem scaled_entry_trace (p k F R S X i t u Y A a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one t) (unit : Γ ⊢[PRAAx] neg (dvd p t))
    (inv : Γ ⊢[PRAAx] rem (t*u) (pw p k) ≐ rem one (pw p k))
    (h : Γ ⊢[PRAAx] clearedTable p k (pw p i) (succ t) Y A)
    (ha : Γ ⊢[PRAAx] a ≐ coeffScale (pw p k) F (traceScalar (pw p k) t u A)
      (coeffPower (pw p k) F R S X i)) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i (rationalTrace Y t) a := by
  have trace := rational_trace_agreement _ _ _ _ _ _ _ hp ht unit inv h
  exact scaled_entry_of_agreement _ _ _ _ _ _ _ _ _ _ hp trace.andE₁ trace.andE₂ ha

#print axioms scaled_entry_of_agreement
#print axioms scaled_entry_trace

end LeanProofs.IPRA.Algebra.FiniteSeries
