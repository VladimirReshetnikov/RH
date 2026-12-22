import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderDivides
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul

/-!
# Exact orders from residues at successive powers

For a unit `g` the first exponent of the form `p^s` giving residue one
determines its order. To check this, it suffices to know the residues
one level higher, where a single extra digit records the first return.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides (order_dvd_of_pow pow_of_order_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (divisor_of_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A unit has order p^s if this exponent gives the trivial
residue and the preceding power of p, when defined, does not. -/
theorem exact_order (p g M s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (cop : Γ ⊢[PRAAx] gcd g M ≐ one)
    (hit : Γ ⊢[PRAAx] rem (pw g (pw p s)) M ≐ rem one M)
    (previous : Γ ⊢[PRAAx] le one s ⟶ neg (rem (pw g (pw p (pred s))) M ≐ rem one M)) :
    Γ ⊢[PRAAx] ord g M ≐ pw p s := by
  let O := ord g M
  let e := val p O
  let t := pred s
  have d := order_dvd_of_pow cop hM hit
  have exp := divisor_of_power hp d
  have ge : Γ ⊢[PRAAx] le s e := by
    refine .orE (lt_or_le e s) ?_ Prf.hyp0
    let Δ := lt e s :: Γ
    have less : Δ ⊢[PRAAx] lt e s := Prf.hyp0
    have hOne : Δ ⊢[PRAAx] le one s := le_trans (Common.one_le_succ e) less
    have sPos : Δ ⊢[PRAAx] s ≐ succ t := Common.pos_of_one_le hOne
    have small : Δ ⊢[PRAAx] le e t :=
      Common.le_of_lt_succ (lt_congr (.eqRefl _) sPos less)
    have dSmall : Δ ⊢[PRAAx] dvd O (pw p t) :=
      dvd_congr_left exp.andE₁.wk.eqSymm (Common.pw_dvd_of_le p small)
    exact .botE _ (.impE (.impE previous.wk hOne) (pow_of_order_dvd cop.wk hM.wk dSmall))
  exact exp.andE₁.eqTrans (congrAp2 powF (le_antisymm exp.andE₂ ge) (.eqRefl p))

/-- Encode the first nonzero digit of `x − 1` by its residue one level higher. -/
theorem residue_of_witness {p M x : PTm n} (u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hM : Γ ⊢[PRAAx] lt one M)
    (witness : Γ ⊢[PRAAx] x ≐ one+M*(one+p*u)) :
    Γ ⊢[PRAAx] rem x (p*M) ≐ one+M := by
  have low : Γ ⊢[PRAAx] lt (one+M) (p*M) :=
    le_trans (b := two*M) (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right M hM))
      (mul_le_mul_right M hp)
  have eq : Γ ⊢[PRAAx] x ≐ (p*M)*u+(one+M) := by ipra_lc natEq witness
  exact (div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) low)) eq low).andE₂

theorem witness_of_residue {p M x : PTm n} (h : Γ ⊢[PRAAx] rem x (p*M) ≐ one+M) :
    Γ ⊢[PRAAx] x ≐ one+M*(one+p*quo x (p*M)) := by
  ipra_lc natEq (div_mod_eq (Γ := Γ) x (p*M)) + natEq h

theorem rem_one_of_residue {p M x : PTm n} (h : Γ ⊢[PRAAx] rem x (p*M) ≐ one+M) :
    Γ ⊢[PRAAx] rem x M ≐ rem one M :=
  (rem_of_eq (witness_of_residue h)).eqTrans (Division.rem_add_mul _ _ _)

/-- The same digit rules out residue one at the larger modulus. -/
theorem nontrivial_of_residue {p M P x : PTm n}
    (hM : Γ ⊢[PRAAx] lt one M) (hP : Γ ⊢[PRAAx] le one P)
    (step : Γ ⊢[PRAAx] M ≐ p*P) (h : Γ ⊢[PRAAx] rem x (p*P) ≐ one+P) :
    Γ ⊢[PRAAx] neg (rem x M ≐ rem one M) := by
  have small := (Division.div_mod_of_lt (Common.pos_of_one_le (le_of_lt hM)) hM).andE₂
  have read := (congrAp2 remF (.eqRefl x) step).eqTrans h
  have lt : Γ ⊢[PRAAx] lt one (one+P) := le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left one hP)
  exact .impI ((Common.ne_of_lt lt).wk.impE
    (small.wk.eqSymm.eqTrans (Prf.hyp0.eqSymm.eqTrans read.wk)))

/-- At adjacent levels `P` and `M = pP`, the current and preceding powers
of `g` have residues `1 + M` and `1 + P` one digit further up. The
preceding level is needed only for a positive exponent index. -/
theorem exact_order_of_residues {p g M P s : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hM : Γ ⊢[PRAAx] lt one M) (hP : Γ ⊢[PRAAx] le one P)
    (cop : Γ ⊢[PRAAx] gcd g M ≐ one)
    (hit : Γ ⊢[PRAAx] rem (pw g (pw p s)) (p*M) ≐ one+M)
    (prev : Γ ⊢[PRAAx] rem (pw g (pw p (pred s))) (p*P) ≐ one+P)
    (step : Γ ⊢[PRAAx] le one s ⟶ M ≐ p*P) :
    Γ ⊢[PRAAx] ord g M ≐ pw p s :=
  exact_order p g M s hp (Common.pos_of_one_le (le_of_lt hM)) cop (rem_one_of_residue hit)
    (.impI (nontrivial_of_residue hM.wk hP.wk (step.wk.impE Prf.hyp0) prev.wk))

/-- A positive exponent returning a unit to one is at least its order. -/
theorem exponent_lower {g M e i : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (cop : Γ ⊢[PRAAx] gcd g M ≐ one)
    (ordEq : Γ ⊢[PRAAx] ord g M ≐ e) (iPos : Γ ⊢[PRAAx] le one i)
    (h : Γ ⊢[PRAAx] rem (pw g i) M ≐ rem one M) :
    Γ ⊢[PRAAx] le e i :=
  dvd_le_of_pos (dvd_congr_left ordEq (order_dvd_of_pow cop hM h)) (Common.pos_of_one_le iPos)

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerOrder

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendPrimePowerOrder
export LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerOrder
  (exact_order)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendPrimePowerOrder
