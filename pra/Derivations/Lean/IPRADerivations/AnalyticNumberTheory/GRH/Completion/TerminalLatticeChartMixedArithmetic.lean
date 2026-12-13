import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedLocal

/-! Use local integrality and a global denominator divisor for
the same charged trace. The p-free scaling in the existing grid is
therefore sufficient without any additional rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalIntegerNormalization (normalize positive_form)
open RationalArgmin (denominator_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localRow (p c T m j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ integral (Syn.shift p)
    (charged (Syn.shift c) (cell (Syn.shift T) (var 0) (Syn.shift j)) (Syn.shift j)))

def dividesRow (c Z T m j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    dvd (denominatorOf (charged (Syn.shift c) (cell (Syn.shift T) (var 0) (Syn.shift j))
      (Syn.shift j))) (spacing (Syn.shift Z) (Syn.shift m)))

ipra_subst localRow [Syn.subst_shift,Syn.shift_subst,RationalDeterminantPrimeIntegral.subst_integral]
ipra_subst dividesRow [Syn.subst_shift,Syn.shift_subst]

theorem arithmetic_row (p c F G T m j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] localRow p c T m j)
    (hd : Γ ⊢[PRAAx] dividesRow c (orbit (action c F G m) m j) T m j) :
    Γ ⊢[PRAAx] arithmeticRow m T j (factorAt p c F G m j) := by
  unfold arithmeticRow
  ipra_enter [hi] with [hp,h,hd] using [Fermat.subst_prime,subst_multiply]
  ipra_scope i sh Δ
  ipra_specialize h at i as a with [hi] using [localRow,RationalDeterminantPrimeIntegral.subst_integral]
  ipra_specialize hd at i as b with [hi] using [dividesRow]
  exact charged_integer _ _ _ _ _ hp a b

#print axioms arithmetic_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
