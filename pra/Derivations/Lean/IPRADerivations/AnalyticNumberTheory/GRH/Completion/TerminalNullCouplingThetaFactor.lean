import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLambdaCongr
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDigitList

/-! Compute the integral factor in the local parameter algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (labelRange subst_labelRange substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The integral factor is V^d W_z times the ordered product of the lambda entries.
The scalar from the exponential and all powers of the parameter are handled separately. -/
def factor (q d F R S V W Λ A B L z : PTm n) :=
  monicMul q F R S (monicMul q F R S (monicPower q F R S V d) (entry W z))
    (lambdaProduct q F R S Λ A B L)
ipra_subst factor [subst_monicMul,subst_monicPower,subst_entry,subst_lambdaProduct]

theorem factor_congr (q d F R S V W Λ A B A' B' L z : PTm n)
    (ha : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift A') (var 0)))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift B) (var 0) ≐ entry (Syn.shift B') (var 0))) :
    Γ ⊢[PRAAx] factor q d F R S V W Λ A B L z ≐ factor q d F R S V W Λ A' B' L z :=
  HeckeColengthResidueAlgebra.product_congr _ _ _ (.eqRefl _)
    (lambda_congr q F R S Λ A B A' B' L ha hb)

#print axioms factor_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
