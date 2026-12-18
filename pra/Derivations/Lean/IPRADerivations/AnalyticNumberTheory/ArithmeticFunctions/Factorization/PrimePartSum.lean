import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.AlgebraTactics

/-!
# A uniform upper bound for the sum of the p-parts of consecutive integers

For any p ≥ 2 and N < p^H, the sum of p^vₚ(j) over 1 ≤ j ≤ N is at most HN.
Indeed the sum of p^k ⌊N/p^k⌋ over k < H grows by at least p^vₚ(j) at j,
as witnessed by the summand at k = vₚ(j).
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_val_pos val_dvd cof_eq)
open LeanProofs.IPRA.Division (mul_quo_le quo_mono quo_lt_of_lt_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N H k : PTm n}

def part (p j : PTm n) := pw p (val p j)
ipra_subst part [val,pw,subst_ap2]

private def body : PTm 2 := part (var 1) (succ (var 0))

def total (p N : PTm n) := ap2 (sumF body) N p
ipra_subst total

theorem total_zero (p : PTm n) : Γ ⊢[PRAAx] total p zero ≐ zero :=
  sum_zero body p

theorem total_succ (p N : PTm n) :
    Γ ⊢[PRAAx] total p (succ N) ≐ total p N + part p (succ N) := by
  simpa [total,inst2,body] using (sum_succ' (Γ := Γ) body N p)

theorem val_lt (hp : Γ ⊢[PRAAx] le two p) (hN : Γ ⊢[PRAAx] le one N)
    (small : Γ ⊢[PRAAx] lt N (pw p H)) : Γ ⊢[PRAAx] lt (val p N) H := by
  ipra_cases (lt_or_le (val p N) H) as [ok,bad] with [hp,hN,small]
  · exact ok
  · have e := dvd_le' (pw_val_pos hp) val_dvd (Common.pos_of_one_le hN)
    exact le_lt_absurd _ (le_trans (pw_le_pw_exp (le_trans Common.one_le_two hp) bad) e) small

private def block (p k N : PTm n) := pw p k * quo N (pw p k)
ipra_subst block [pw,quo,subst_ap2]

private def gain (p k N : PTm n) := monus (block p k (succ N)) (block p k N)
ipra_subst gain [subst_block]

private def blocks : PTm 2 := block (fstT (var 1)) (var 0) (sndT (var 1))
private def gains : PTm 2 := gain (fstT (var 1)) (var 0) (sndT (var 1))

private theorem blocks_at (p k N : PTm n) :
    Γ ⊢[PRAAx] inst2 blocks k (pairT p N) ≐ block p k N := by ipra_eval [blocks,subst_block]

private theorem gains_at (p k N : PTm n) :
    Γ ⊢[PRAAx] inst2 gains k (pairT p N) ≐ gain p k N := by ipra_eval [gains,subst_gain]

private theorem enough (N : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (part p (succ N)) (gain p (val p (succ N)) N) := by
  have e := cof_eq (m := succ N) hp
  have lt := quo_lt_of_lt_mul (pw_val_pos hp) (lt_congr (.eqRefl N) e (le_refl (succ N)))
  have h := mul_le_mul_left (part p (succ N)) lt
  have b : Γ ⊢[PRAAx] le (block p (val p (succ N)) N + part p (succ N))
      (block p (val p (succ N)) (succ N)) := le_congr (mul_succ _ _) (.eqRefl _) h
  have pos := le_trans (le_add_right _ _) b
  unfold gain
  ipra_le sl b with natEq (eq_add_of_le pos)

private def upper (p H N : PTm n) := ap2 (sumF blocks) H (pairT p N)
ipra_subst upper

private theorem upper_succ (H N : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] upper p H (succ N) ≐ upper p H N + ap2 (sumF gains) H (pairT p N) := by
  refine Prf.eqTrans ?_ (sum_add blocks gains _ _)
  refine sum_congr_bounded blocks (addBody blocks gains) _ _ _ ?_
  ipra_enter [_hi] with [hp] using [subst_inst2,subst_pairT]
  have h := quo_mono (Common.pos_pw (Common.pos_of_two_le hp) (var 0)) (le_succ_self (Syn.shift N))
  rw [inst2_addBody]
  exact (blocks_at _ _ _).eqTrans ((eq_add_of_le (mul_le_mul_left _ h)).eqTrans
    (congrAdd (blocks_at _ _ _).eqSymm (gains_at _ _ _).eqSymm))

private theorem increase (hp : Γ ⊢[PRAAx] le two p)
    (small : Γ ⊢[PRAAx] lt (succ N) (pw p H)) :
    Γ ⊢[PRAAx] le (upper p H N + part p (succ N)) (upper p H (succ N)) := by
  have low := val_lt hp (Common.one_le_succ _) small
  exact le_congr (.eqRefl _) (upper_succ H N hp).eqSymm (add_le_add_left _
    (le_trans (enough N hp) (le_congr (gains_at p _ N) (.eqRefl _) (sum_term_le gains low))))

private theorem total_le_upper (hp : Γ ⊢[PRAAx] le two p)
    (small : Γ ⊢[PRAAx] lt N (pw p H)) : Γ ⊢[PRAAx] le (total p N) (upper p H N) := by
  ipra_induct_upto N using [subst_le,subst_total,subst_upper]
  · exact le_congr (total_zero _).eqSymm (.eqRefl _) (zero_le _)
  · ipra_step [ih,hi] with [hp,small] using [subst_total,subst_upper,subst_le,subst_lt,pw,subst_ap2]
    exact le_congr (total_succ _ _).eqSymm (.eqRefl _)
      (le_trans (add_le_add_right _ ih) (increase hp (lt_of_le_of_lt hi small)))

theorem total_le (hp : Γ ⊢[PRAAx] le two p) (small : Γ ⊢[PRAAx] lt N (pw p H)) :
    Γ ⊢[PRAAx] le (total p N) (H*N) := by
  refine le_trans (total_le_upper hp small) (sum_le_uniform_bound blocks ?_)
  ipra_enter [_hi] with [hp] using [subst_inst2,subst_pairT]
  exact le_congr (blocks_at _ _ _).eqSymm (.eqRefl _)
    (mul_quo_le (Common.pos_pw (Common.pos_of_two_le hp) _))

#print axioms val_lt
#print axioms total_le

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum
