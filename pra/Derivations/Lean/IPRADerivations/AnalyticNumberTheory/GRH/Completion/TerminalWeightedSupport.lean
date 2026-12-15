import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorialSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedWitness

/-! A single factorial divisibility certificate removes all checks
beyond the source prime range. Its exponent is arbitrary and does
not enter the archimedean or finite valuation budgets. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open Primes (prime)
open TerminalLocalDenominator (total subst_total positive)
open TerminalWeightedDefault (programs)
open TerminalWeightedWitness (Tables active)

namespace TerminalWeightedSupport

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem outside (p N E F m P Q h k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (late : Γ ⊢[PRAAx] lt N p)
    (den : Γ ⊢[PRAAx] dvd (total F m P Q h k d) (pw (fact N) E)) :
    Γ ⊢[PRAAx] neg (dvd p (total F m P Q h k d)) :=
  FactorialSupport.not_dvd_of_factorial_power p N E _ hp late
    (Common.pos_of_one_le (positive _ _ _ _ _ _ _)) den

end TerminalWeightedSupport

namespace TerminalCrossPair.Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def supported (E : PTm 1) := dvd a.badDenominator (pw (fact a.weights.exceptionPrime) E)

def localFamilies (r : PTm 1) (w : Tables) : Fm PTm 1 :=
  .all (lt (var 0) (Syn.shift (TerminalSourceCredit.count a.weights)) ⟶ prime (var 0) ⟶
    active w a.weights.rounded r a.F a.degree (var 0) (Syn.shift a.P) (Syn.shift a.Q)
      (Syn.shift a.h) (Syn.shift a.k) (Syn.shift a.d) (Syn.shift (var 0)))

theorem witnesses_of_support (r E : PTm 1) (w : Tables)
    (den : Γ ⊢[PRAAx] a.supported E) (families : Γ ⊢[PRAAx] a.localFamilies r w) :
    Γ ⊢[PRAAx] a.witnesses r w := by
  unfold supported badDenominator at den
  unfold witnesses
  ipra_enter [_hi,hp] with [den] using [dvd,subst_total,fact,TerminalSourceCredit.count]
  unfold TerminalWeightedWitness.test
  ipra_split!
  · ipra_enter [early] with [hp]
    exact (families.allOpen.wk.wk.wk.impE early).impE hp
  · ipra_enter [late] with [hp,den]
    have read (f : PTm 1) : (SignedGammaWindowSelection.Grid.scalarAt f (var 1) : PTm 2) = Syn.shift f :=
      TerminalWeightedWitness.read f
    rw [read,read]
    exact TerminalWeightedSupport.outside _ _ _ _ _ _ _ _ _ _ hp late den

theorem columns_of_support (r E : PTm 1) (w : Tables) (power : a.power = one)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (den : Γ ⊢[PRAAx] a.supported E) (families : Γ ⊢[PRAAx] a.localFamilies r w) :
    Γ ⊢[PRAAx] a.columnChecks r (programs a.weights.rounded a.F a.degree w.L w.R w.U zero) :=
  a.columns_of_witnesses r w power hm (a.witnesses_of_support r E w den families)

#print axioms columns_of_support

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
