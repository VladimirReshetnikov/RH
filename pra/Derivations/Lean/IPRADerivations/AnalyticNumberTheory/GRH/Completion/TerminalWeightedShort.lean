import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedPrice

/-! Split the input condition at the rank. On a short column check
the ordinary denominators after multiplication by q. On every other
column check the original denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedShort

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)
open TerminalWeightedCount (flag subst_flag short long)
open TerminalWeightedGram (columns columnRow)
open TerminalWeightedLocal (weighted coefficients subst_coefficients ordinary get)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def check (p q r i C H : PTm n) :=
  (lt i r ⟶ coefficients p q C H) ⋏ (le r i ⟶ TerminalLocalCoefficient.coefficients p C H)

def row (p q r A k d t : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶ check (Syn.shift p) (Syn.shift q) (Syn.shift r) (var 0)
    (cell (Syn.shift A) (Syn.shift t) (var 0)) (succ (Syn.shift d)))

def matrix (p q r A h k d : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift h) ⟶ row (Syn.shift p) (Syn.shift q) (Syn.shift r)
    (Syn.shift A) (Syn.shift k) (Syn.shift d) (var 0))

ipra_subst check [subst_lt,subst_coefficients,TerminalLocalCoefficient.subst_coefficients]
ipra_subst row [subst_lt,subst_cell,subst_check,Syn.subst_shift,Syn.shift_subst]
ipra_subst matrix [subst_lt,subst_row,Syn.subst_shift,Syn.shift_subst]

theorem one_copy (p q x : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] weighted p q x) :
    Γ ⊢[PRAAx] weighted p (power q one) x := by
  have e := (power_succ (Γ := Γ) q zero).eqTrans (multiply_congr (power_zero _) (.eqRefl _))
  exact TerminalLocalCoefficient.transfer _ ((multiply_congr e (.eqRefl _)).eqTrans
    (multiply_associative _ _ _)) (ordinary _ _ hp h)

theorem weight (p q r i C H : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] check p q r i C H) :
    Γ ⊢[PRAAx] coefficients p (power q (flag r i)) C H := by
  ipra_cases (lt_or_le i r) as [yes,no] with [hp,h]
  · have source := h.andE₁.impE yes
    ipra_rw [short r i yes] using [subst_coefficients,subst_power]
    unfold coefficients
    ipra_enter [ht] with [hp,source] using [Fermat.subst_prime,subst_coefficients,subst_power]
    exact one_copy _ _ _ hp (get _ _ _ _ _ source ht)
  · have source := h.andE₂.impE no
    ipra_rw [long r i no,power_zero q] using [subst_coefficients,subst_power]
    unfold coefficients
    ipra_enter [ht] with [hp,source] using [Fermat.subst_prime,TerminalLocalCoefficient.subst_coefficients]
    exact ordinary _ _ hp (TerminalLocalCoefficient.get _ _ _ _ source ht)

theorem checked (p q r A h k d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] matrix p q r A h k d) : Γ ⊢[PRAAx] columns p q r A h k d := by
  unfold columns columnRow
  ipra_enter [ht,hi] with [hp,a] using [Fermat.subst_prime,subst_matrix,subst_power,subst_flag]
  ipra_scope [t,i] sh Δ
  ipra_specialize a at t as b with [ht] using [matrix,subst_row]
  ipra_specialize b at i as c with [hi] using [row,subst_check,subst_cell]
  exact weight _ _ _ _ _ _ hp c

#print axioms checked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedShort
