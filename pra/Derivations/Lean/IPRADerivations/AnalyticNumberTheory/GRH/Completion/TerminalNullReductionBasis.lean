import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyProjected
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegerAgreement

/-! Identify the marking basis weight with the natural representative
of its two signed components. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalIntegerNormalization (integerCode)

export RationalPrimeDivisibility (normalized_integer agree_integers agree_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem basis_agreement (p k z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] agreesAt p k (natCode (basisWeight (pw p k) z))
      (integerCode (⟨fstT z,sndT z⟩ : ZT n)) :=
  RationalPrimeDivisibility.pair_agreement p k z hp

#print axioms basis_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
