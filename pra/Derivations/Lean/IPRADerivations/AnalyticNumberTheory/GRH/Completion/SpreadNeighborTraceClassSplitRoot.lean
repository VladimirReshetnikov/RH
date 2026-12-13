import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitGenerator
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient

/-! An explicit primitive q-th root modulo the square of a split prime. Raising a primitive residue to p preserves it modulo p and kills the extra p in the Euler exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime

def stride (p q : PTm n) := quo p q
def root (p q : PTm n) := pw (pw (generator p) p) (stride p q)
def wave (p q i : PTm n) := pw (root p q) i

ipra_subst stride
ipra_subst root [subst_generator,subst_stride]
ipra_subst wave [subst_root]

theorem stride_eq (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) :
    Γ ⊢[PRAAx] monus p one ≐ q*stride p q := by
  have e := (div_mod_at (x := p) (Common.pos_of_one_le hq)).andE₁.eqTrans (congrAdd (.eqRefl _) ap)
  unfold stride
  ipra_lc natEq e - natEq (eq_add_of_le (le_trans Common.one_le_two hp.andE₁))

theorem stride_pos (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) :
    Γ ⊢[PRAAx] le one (stride p q) := by
  apply OrderTactics.one_le_of_ne_zero
  have e := stride_eq hp hq ap
  have h := eq_add_of_le (le_trans Common.one_le_two hp.andE₁)
  refine .impI ?_
  have d := e.wk.eqTrans ((congrMul (.eqRefl q) Prf.hyp0).eqTrans (mul_zero _))
  exact lt_irrefl one _ (by ipra_le! with [hp.andE₁.wk,h.wk,d])

theorem cop_square (hp : Γ ⊢[PRAAx] Primes.prime p) (hx : Γ ⊢[PRAAx] le one x)
    (hn : Γ ⊢[PRAAx] neg (rem x p ≐ zero)) :
    Γ ⊢[PRAAx] gcd x (p*p) ≐ one :=
  let u := Common.pos_of_one_le hx
  let c := gcd_comm_one u (gcd_prime hp hn)
  coprime_mul u c c

theorem square_phi (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] phi (p*p) ≐ p*monus p one := by
  have e := Totient.totient_prime_power_at (k := one) hp
  ipra_rw [Common.pw_two,Common.pw_one] at e using [phi]
  ipra_lc natEq e + 𝔞 p*natEq (eq_add_of_le (le_trans Common.one_le_two hp.andE₁))

theorem period (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) :
    Γ ⊢[PRAAx] rem (wave p q q) (p*p) ≐ rem one (p*p) := by
  have g := generator_spec hp
  have c := cop_square hp (OrderTactics.one_le_of_ne_zero g.andE₂)
    (.impI (g.andE₂.wk.impE ((Euler.rem_small hp.andE₁ g.andE₁).eqSymm.wk.eqTrans .hyp0)))
  have u := le_trans Common.one_le_two hp.andE₁
  have e := Euler.euler_at c (Common.pos_of_one_le (Common.one_le_mul p p u u))
  unfold wave root
  ipra_rw [pw_pow,pw_pow,mul_comm (stride p q) q,← stride_eq hp hq ap,← square_phi hp]
  exact e

theorem wave_mod (hp : Γ ⊢[PRAAx] Primes.prime p) (q i : PTm n) :
    Γ ⊢[PRAAx] rem (wave p q i) p ≐ rem (pw (generator p) (stride p q*i)) p :=
  (congrAp2 remF (pw_pow _ _ _) (.eqRefl _)).eqTrans
    (Order.pw_rem_congr (prime_eq_succ_pred hp) (Fermat.fermat_at hp _) _)

theorem distinct (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q)
    (same : Γ ⊢[PRAAx] rem (wave p q i) p ≐ rem (wave p q j) p) : Γ ⊢[PRAAx] i ≐ j := by
  have s := stride_pos hp hq ap
  have e := (mul_comm (stride p q) q).eqTrans (stride_eq hp hq ap).eqSymm
  exact Common.mul_cancel_eq (Common.pos_of_one_le s) (primitive hp
    (lt_congr (.eqRefl _) e (Order.mul_lt_mul_left s hi))
    (lt_congr (.eqRefl _) e (Order.mul_lt_mul_left s hj))
    ((wave_mod hp q i).eqSymm.eqTrans (same.eqTrans (wave_mod hp q j))))

#print axioms period
#print axioms distinct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
