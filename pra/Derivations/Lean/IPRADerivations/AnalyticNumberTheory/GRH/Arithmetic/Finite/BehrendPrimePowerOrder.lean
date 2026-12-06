import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderDivides
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.Smooth

/-! Recover an exact prime-power order from the first congruent
power in a prime-power tower. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendPrimePowerOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord mu)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides (order_dvd_of_pow pow_of_order_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_eq_succ_pred cof_not_dvd pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one val_unique not_val_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.Smooth (pw_dvd_exp)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_of_eq' eq_of_dvd' dvd_trans' gcd_comm_one eq_one_of_coprime_dvd)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem divisor_power (p d j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (divides : Γ ⊢[PRAAx] dvd d (pw p j)) :
    Γ ⊢[PRAAx] d ≐ pw p (val p d) ⋏ le (val p d) j := by
  let e := val p d
  let U := pw p e
  let P := pw p j
  let c := quo d U
  have pLe : Γ ⊢[PRAAx] le two p := hp.andE₁
  have pPosBase : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_two_le pLe
  have pPos : Γ ⊢[PRAAx] P ≐ succ (pred P) := pw_pos' pPosBase j
  have uPos : Γ ⊢[PRAAx] U ≐ succ (pred U) := pw_pos' pPosBase e
  have cPos : Γ ⊢[PRAAx] c ≐ succ (pred c) := cof_eq_succ_pred pLe hd
  have split : Γ ⊢[PRAAx] d ≐ U*c := cof_eq pLe
  have copPrime := gcd_comm_one cPos (gcd_prime hp (cof_not_dvd pLe hd))
  have cDvd : Γ ⊢[PRAAx] dvd c d :=
    dvd_of_eq' cPos (split.eqTrans (mul_comm _ _))
  have cOne := eq_one_of_coprime_dvd cPos (coprime_pow cPos copPrime j)
    (dvd_trans' cPos hd cDvd divides)
  have exactPower := split.eqTrans ((congrMul (.eqRefl U) cOne).eqTrans (Common.mul_one_right U))
  have powerDvd : Γ ⊢[PRAAx] dvd U P := dvd_congr_left exactPower divides
  have valJ : Γ ⊢[PRAAx] val p P ≐ j :=
    val_unique pLe pPos (Common.mul_one_right P).eqSymm (not_dvd_one pLe)
  refine .andI exactPower (.orE (lt_or_le j e) ?_ Prf.hyp0)
  exact le_congr (.eqRefl _) valJ.wk (not_val_lt pLe.wk pPos.wk (eq_of_dvd' uPos.wk powerDvd.wk)
    (lt_congr valJ.wk.eqSymm (.eqRefl _) Prf.hyp0))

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
  have posP : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_two_le hp.andE₁
  have d := order_dvd_of_pow cop hM hit
  have exp := divisor_power p O s hp (Common.succ_pos (mu g M)) d
  have ge : Γ ⊢[PRAAx] le s e := by
    refine .orE (lt_or_le e s) ?_ Prf.hyp0
    let Δ := lt e s :: Γ
    have less : Δ ⊢[PRAAx] lt e s := Prf.hyp0
    have hOne : Δ ⊢[PRAAx] le one s := le_trans (Common.one_le_succ e) less
    have sPos : Δ ⊢[PRAAx] s ≐ succ t := Common.pos_of_one_le hOne
    have small : Δ ⊢[PRAAx] le e t :=
      Common.le_of_lt_succ (lt_congr (.eqRefl _) sPos less)
    have dSmall : Δ ⊢[PRAAx] dvd O (pw p t) :=
      dvd_congr_left exp.andE₁.wk.eqSymm (pw_dvd_exp posP.wk small)
    exact .botE _ (.impE (.impE previous.wk hOne) (pow_of_order_dvd cop.wk hM.wk dSmall))
  exact exp.andE₁.eqTrans (congrPw (.eqRefl p) (le_antisymm exp.andE₂ ge))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendPrimePowerOrder
