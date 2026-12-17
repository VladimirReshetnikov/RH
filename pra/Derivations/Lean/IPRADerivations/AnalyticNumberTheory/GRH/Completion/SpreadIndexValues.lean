import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEffectivePrice

/-! The inverse of a selected change of basis is priced before the
outer power. Specialize the graph estimate at exponent one and read
the resulting request at any prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open FactorVector (subst_val)
open Fermat (subst_prime)
open Primes (prime)
open RationalGraphColumns (divisor)
open RationalGreedySubspaceSelection (greedyBasis greedyRank)
open RationalLocalClearing (allBudgets valuesAt)
open RationalMatrixAlgebra (matMul)
open RationalSymmetricFactorization (symmetric positivePivots)
open TerminalEffectivePrice (subst_request)
open TerminalIndexEffective (request)
open TerminalOriginalPrimeExponent (SourceData)
open Valuation (val)
open ValuationMul (val_congr)

variable (w : SourceData) (τ h : PTm 1)

theorem selected_values {Γ : List (Fm PTm 1)} (U : PTm 2) (R G L N m b y : PTm 1)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (tests : Γ ⊢[PRAAx] allBudgets U R L N m b y (price (sourceIndex w) w.placeCount h)) :
    let B := greedyBasis U G N m b y τ
    let k := greedyRank U G N m b y τ
    let d := divisor (matMul R B L m k) L k
    Γ ⊢[PRAAx] valuesAt d (request w one τ h (var 0) (Syn.shift (var 0 : PTm 1))) := by
  intro B k d
  have src := selected_request w one τ h U R G L N m b y sym piv hN tests
  have e := Order.shift_eq (pw_one (Γ := Γ) d)
  exact .allI (.impI (le_congr (val_congr _ e.wk) (.eqRefl _) (src.allOpen.wk.impE Prf.hyp0)))

theorem request_at {n : ℕ} {Γ : List (Fm PTm n)} {d x p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hval : Γ ⊢[PRAAx] valuesAt d (request w one τ h (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] le (val p d) (request w one τ h p x) := by
  ipra_elim hval at p with [hp] using [valuesAt,subst_prime,subst_val,subst_request]

#print axioms selected_values
#print axioms request_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
