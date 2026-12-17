import IPRADerivations.Analysis.Polynomials.Products.RationalIntegerCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleDomain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedWitness

/-! # Integrality of the fixed modulus at every prime

Normalization preserves the integer coefficients of the input generator.
Read them under the prime binder used by the mixed column tests. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open CyclotomicRowsIntegerScalars (local_of_integer)
open Primes (prime)
open TerminalLatticeSample (fieldInput fixed)
open TerminalLatticeSource (integers normalized_integers subst_integers)
open TerminalLocalCoefficient (coefficients)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {Γ : List (Fm PTm 1)}

theorem fixed_modulus (a : Data 1) (cut r : PTm 1)
    (h : Γ ⊢[PRAAx] fieldInput a cut r) :
    Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ coefficients (var 0)
      (atInput (fixed a cut r) (Syn.shift (var 0 : PTm 1))).modulus
      (atInput (fixed a cut r) (Syn.shift (var 0 : PTm 1))).degree) := by
  have int : Γ ⊢[PRAAx] integers (fixed a cut r).modulus (fixed a cut r).degree :=
    normalized_integers a.generator a.degree h.andE₂.andE₁
  simp only [atInput,TerminalWeightedWitness.read]
  ipra_enter [hp] with [int] using [subst_integers]
  unfold coefficients
  ipra_enter [hi] with [hp,int] using [Fermat.subst_prime,subst_integers]
  apply local_of_integer _ _ hp
  ipra_elim int at (var 0) with [hi] using [integers]

#print axioms fixed_modulus

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
