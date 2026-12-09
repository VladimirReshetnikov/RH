import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticCharacter

/-!
Expected original types for the abbreviation-only pilot.
Status: NOT COMPILED in this review. These checks retain the original expanded
formulas, so the proposed named formulas must elaborate to these same types.
Run this file in both the baseline and candidate checkout with Lean 4.32.0.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReviewSignatureChecks
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus pred)
open LeanProofs.ConciseIPRA.Syn (var)
variable {k : Nat} {Γ : List (Fm PTm k)}

example {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift p) ⟶
      le (inst2 quartC0 (var 0) (Syn.shift m) + inst2 quartC1 (var 0) (Syn.shift m) +
        inst2 quartC2 (var 0) (Syn.shift m) + inst2 quartC3 (var 0) (Syn.shift m)) (succ zero)) :=
  quart_bound hp hpm

#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.quart_bound

example {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift p)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift p)) ⟶
      (inst2 quartC0 (rem (var 1 * var 0) (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift m)) ≐
        inst2 quartC0 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC0 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC1 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC3 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC2 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC2 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC3 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC1 (var 0) (Syn.shift (Syn.shift m)))))) :=
  quart_mul0 hp hpm

#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.quart_mul0

example {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift p)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift p)) ⟶
      (inst2 quartC1 (rem (var 1 * var 0) (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift m)) ≐
        inst2 quartC0 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC1 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC1 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC0 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC2 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC3 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC3 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC2 (var 0) (Syn.shift (Syn.shift m)))))) :=
  quart_mul1 hp hpm

#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.quart_mul1

example {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift p)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift p)) ⟶
      (inst2 quartC2 (rem (var 1 * var 0) (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift m)) ≐
        inst2 quartC0 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC2 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC1 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC1 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC2 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC0 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC3 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC3 (var 0) (Syn.shift (Syn.shift m)))))) :=
  quart_mul2 hp hpm

#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.quart_mul2

example {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift p)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift p)) ⟶
      (inst2 quartC3 (rem (var 1 * var 0) (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift m)) ≐
        inst2 quartC0 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC3 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC1 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC2 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC2 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC1 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC3 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC0 (var 0) (Syn.shift (Syn.shift m)))))) :=
  quart_mul3 hp hpm

#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.quart_mul3

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReviewSignatureChecks
