import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSigned
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedUniform

/-! Reduce the three integral recurrences to coefficient valuations.
Use a single unscaled relation per element. For the Gram multiplier
the j-th coefficient is charged (m−j)(a−b), for the two cofactors
the charge is zero. Vanishing coefficients need no inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 405000
set_option maxRecDepth 8300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open PhiLower (prime_two)
open Primes (prime)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (ratio)
open TerminalIndexedCompanion (unit)
open TerminalIndexedHomogeneous (prices adjusted)
open TerminalIndexedSolver (solution solve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def recurrence (F G m : PTm n) := solution two F G m one zero zero
def priced (p F G m a b : PTm n) := prices p a b (recurrence F G m) m
def digitsAt (p F G m a b : PTm n) := adjusted p a b (recurrence F G m) m

theorem integral_relation (p F G X m a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] generated p F G X m a b)
    (h : Γ ⊢[PRAAx] priced p F G m a b) :
    Γ ⊢[PRAAx] monic p X (unit m) m (digitsAt p F G m a b) := by
  have c := solve two F G m one zero zero (Γ := Γ) prime_two len hf
  have t := TerminalIndexedUniform.transport p F G m one a b (recurrence F G m) hp len hf c
  have e := of_scalar p F G X m a b (digitsAt p F G m a b) hp hm len hf hx t
  exact .andI (TerminalIndexedHomogeneous.integral p a b (recurrence F G m) m hp h) e

def valuations (p F A U V m a b : PTm n) :=
  priced p F A m a b ⋏ priced p F U m zero zero ⋏ priced p F V m zero zero

theorem field_relations (p F A U V c m a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (ha : Γ ⊢[PRAAx] rowShape A m zero) (hu : Γ ⊢[PRAAx] rowShape U m zero)
    (hv : Γ ⊢[PRAAx] rowShape V m zero) (hc : Γ ⊢[PRAAx] c ≐ ratio p a b)
    (h : Γ ⊢[PRAAx] valuations p F A U V m a b) :
    Γ ⊢[PRAAx] fieldRelations p F A U V c m
      (digitsAt p F A m a b) (digitsAt p F U m zero zero) (digitsAt p F V m zero zero) := by
  have x := integral_relation p F A (scaled F A c m) m a b hp hm len hf
    (charged _ _ _ _ _ _ _ hm len hf ha hc) h.andE₁
  have y := integral_relation p F U (multiplicationMatrix F U m) m zero zero hp hm len hf
    (uncharged _ _ _ _ hm len hf hu) h.andE₂.andE₁
  have z := integral_relation p F V (multiplicationMatrix F V m) m zero zero hp hm len hf
    (uncharged _ _ _ _ hm len hf hv) h.andE₂.andE₂
  exact on_units p (scaled F A c m) (multiplicationMatrix F U m) (multiplicationMatrix F V m) m
    (digitsAt p F A m a b) (digitsAt p F U m zero zero) (digitsAt p F V m zero zero) (.andI x (.andI y z))

#print axioms integral_relation
#print axioms field_relations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
