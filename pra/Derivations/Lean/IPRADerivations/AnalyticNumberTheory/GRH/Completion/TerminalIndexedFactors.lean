import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedClearing

/-! Nonvanishing of the selected norm implies nonvanishing of both
factors in a cleared presentation. This allows different powers to
test their local index losses. No inverse is required. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedFactors

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalPrimeValuation (value nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}


theorem factors (x y : PTm n) (h : Γ ⊢[PRAAx] nonzero (multiply x y)) :
    Γ ⊢[PRAAx] nonzero x ⋏ nonzero y :=
  RationalPrimeFactors.factors x y h

theorem values (p X Y U : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero X)
    (e : Γ ⊢[PRAAx] rationalEq X (multiply Y U)) :
    Γ ⊢[PRAAx] nonzero Y ⋏ nonzero U ⋏ ZT.eq (value p X) (value p Y + value p U) :=
  RationalPrimeFactors.values p X Y U hp hn e

#print axioms factors
#print axioms values

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedFactors
