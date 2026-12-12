import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedCharge

/-! Exact coefficient prices at a finite place, including vanishing
coefficients. The test on the unscaled list is an inequality for
each nonzero coefficient. Normalization turns it into the literal
denominator condition on the scaled list. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedValuation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_greatest')
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open PolynomialBisection (zle_congr)
open Primes (prime)
open RationalArithmetic (multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalNormalForm (wellFormed denominator_positive)
open RationalPrimeValuation (nonzero value value_multiply value_ratio)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalIndexedCharge (weight)
open TerminalIndexedFactors (factors)
open Valuation (val val_eq_succ_pred_of_dvd)
open ValuationMul (val_zero_of_not_dvd not_dvd_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_of_nonnegative (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] wellFormed x)
    (h : Γ ⊢[PRAAx] nonzero x ⟶ zle (ZT.ofNat zero) (value p x)) :
    Γ ⊢[PRAAx] integral p x := by
  let A := zabs (numeratorOf x)
  let D := denominatorOf x
  have hd := Common.pos_of_one_le (denominator_positive (Γ := Γ) x)
  change Γ ⊢[PRAAx] neg (dvd p D)
  ipra_enter [bad] with [hp,hx,h,hd]
  have u : dvd p D :: Γ ⊢[PRAAx] neg (dvd p A) := .impI
    ((not_dvd_one hp.andE₁).wk.impE (dvd_congr hx.andE₂.andE₂.wk
      (gcd_greatest' (prime_eq_succ_pred hp.wk) Prf.hyp0 bad.wk)))
  ipra_cases (zero_or_succ A) as [hz,hs] with [hp,h,hd,bad,u]
  · exact u.impE (dvd_congr hz.eqSymm (rem_zero p))
  have ua := val_zero_of_not_dvd hp.andE₁ hs u
  have vd := Order.zero_lt_of_eq_succ (val_eq_succ_pred_of_dvd hp.andE₁ hd bad)
  have paid := h.impE (Order.zero_lt_of_eq_succ hs)
  have bound := le_congr (zero_add (val p D)) ((add_zero (val p A)).eqTrans ua) paid
  exact le_lt_absurd _ bound vd

def pays (p x a b k : PTm n) :=
  nonzero x ⟶ zle (ZT.ofNat zero) (value p x + ZT.ofNat k*(⟨a,b⟩ : ZT n))
private theorem subst_exponent {l : ℕ} (σ : Fin n → PTm l) (a b : PTm n) :
    ZT.subst σ (⟨a,b⟩ : ZT n) = ⟨Syn.subst σ a,Syn.subst σ b⟩ := rfl

ipra_subst pays [RationalPrimeValuation.subst_nonzero,RationalPrimeValuation.subst_value,subst_exponent]

private theorem read (p x a b k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] ZT.eq (value p (multiply (weight p a b k) x))
      (value p x + ZT.ofNat k*(⟨a,b⟩ : ZT n)) := by
  have q := value_ratio p (k*a) (k*b) hp
  have v := value_multiply p (weight p a b k) x hp q.andE₁ hx
  apply ZT.derive
  rw [ZT.toZ_eq v.andE₂,ZT.toZ_add,weight,ZT.toZ_eq q.andE₂,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZT.toZ,Q.mk_mul,map_mul]
  ring

theorem scaled (p x a b k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (pays p x a b k) (integral p (multiply (weight p a b k) x)) := by
  let y := multiply (weight p a b k) x
  refine .andI ?_ ?_
  · ipra_enter [h] with [hp]
    apply integral_of_nonnegative _ _ hp (multiply_guard _ _)
    ipra_enter [hy] with [hp,h]
    have hx := (factors _ _ hy).andE₂
    exact zle_congr rfl (ZT.toZ_eq (read p x a b k hp hx)).symm (h.impE hx)
  · unfold pays
    ipra_enter [h,hx] with [hp]
    have d := denominator_valuation_zero p y hp h
    have ok : _ ⊢[PRAAx] zle (ZT.ofNat zero) (value p y) :=
      le_congr ((zero_add _).eqTrans d).eqSymm (.eqRefl _) (zero_le _)
    exact zle_congr rfl (ZT.toZ_eq (read p x a b k hp hx)) ok

#print axioms scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedValuation
