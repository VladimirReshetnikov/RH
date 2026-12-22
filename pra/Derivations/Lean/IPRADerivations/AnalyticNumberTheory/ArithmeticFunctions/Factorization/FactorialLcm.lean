import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LcmUpto
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.PairedData

/-! # Removing initial LCM factors from a factorial

The exponent left at a prime `p` after removing the first `k` factors
`lcm(1,…,⌊D/r⌋)` from `D!` is `∑_{i≥1} (⌊D/p^i⌋ ∸ k)`. This holds
even past the last nontrivial factor. The bound on the number of terms
can be reduced as soon as the remaining quotients are at most `k`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.FactorialLcm

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (qB' qB'_at)
open LeanProofs.IPRA.Combinatorics.LegendreFact (ltB inst2_ltB count_lt legendre_fact)
open LcmUpto (lcmu pw_val_le_of_pos le_val_of_pow_le val_le_of_lt_pow)
open Primes (prime)
open Totatives (sg_lt sg_le)
open Valuation (val subst_val lt_pw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def excessBody : PTm 2 :=
  monus (quo (sndT (fstT (var 1))) (pw (fstT (fstT (var 1))) (succ (var 0)))) (sndT (var 1))

def excess (p D k N : PTm n) := ap2 (sumF excessBody) N (pairT (pairT p D) k)

def layerBody : PTm 2 :=
  val (fstT (var 1)) (lcmu (quo (sndT (var 1)) (succ (var 0))))

def layers (p D k : PTm n) := ap2 (sumF layerBody) k (pairT p D)

ipra_subst excess
ipra_subst layers

theorem excess_at (p D k i : PTm n) :
    Γ ⊢[PRAAx] inst2 excessBody i (pairT (pairT p D) k) ≐ monus (quo D (pw p (succ i))) k := by
  ipra_eval! [excessBody,pw,quo]

theorem layer_at (p D k : PTm n) :
    Γ ⊢[PRAAx] inst2 layerBody k (pairT p D) ≐ val p (lcmu (quo D (succ k))) := by
  ipra_eval! [layerBody,subst_val,lcmu,quo]

theorem layers_succ (p D k : PTm n) :
    Γ ⊢[PRAAx] layers p D (succ k) ≐ layers p D k + val p (lcmu (quo D (succ k))) :=
  (sum_succ' layerBody k _).eqTrans (congrAdd (.eqRefl _) (layer_at p D k))

theorem excess_zero (p D : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] excess p D zero D ≐ val p (fact D) := by
  refine .eqTrans ?_ (legendre_fact hp D).eqSymm
  refine sum_congr_bounded excessBody qB' _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT]
  exact (excess_at _ _ _ _).eqTrans ((monus_zero _).eqTrans (qB'_at _ _ _).eqSymm)

/-- One fewer copy of each power at most `D/(k+1)` remains after the next layer. -/
theorem excess_step_at (p D k i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] inst2 excessBody i (pairT (pairT p D) k) ≐
      inst2 excessBody i (pairT (pairT p D) (succ k)) +
        inst2 ltB i (val p (lcmu (quo D (succ k)))) := by
  let v := val p (lcmu (quo D (succ k)))
  let b := pw p (succ i)
  let q := quo D b
  have hb := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ i))
  rw [inst2_ltB]
  refine (excess_at p D k i).eqTrans (.eqTrans ?_
    (congrAdd (excess_at p D (succ k) i).eqSymm (.eqRefl _)))
  ipra_cases (lt_or_le i v) as [inside,outside] with [hp,hb]
  · have small := le_trans (pw_le_pw_exp (le_trans Common.one_le_two hp.andE₁) inside)
      (pw_val_le_of_pos hp (Common.pos_of_one_le (le_trans (Common.one_le_succ i) inside)))
    have active : _ ⊢[PRAAx] le (succ k) q :=
      Division.le_quo_of_mul_le hb (le_trans (mul_le_mul_right _ small)
        (Division.quo_mul_le (Common.succ_pos k)))
    have first := eq_add_of_le (le_trans (le_succ_self k) active)
    have second := eq_add_of_le active
    ipra_lc [q,b] natEq second - natEq first - natEq (sg_lt inside)
  · have absent : le v i :: Γ ⊢[PRAAx] le q k := by
      refine .orE (lt_or_le k q) ?_ Prf.hyp0
      ipra_branch live with [hp,hb,outside]
      have big := le_trans (mul_le_mul_left b live) (Division.mul_quo_le (x := D) hb)
      have present := le_val_of_pow_le hp
        (Division.le_quo_of_mul_le (Common.succ_pos k)
          (le_congr (mul_comm _ _) (.eqRefl _) big))
      exact not_succ_le_self i _ (le_trans present outside)
    exact absent.eqTrans ((congrAdd (le_trans absent (le_succ_self k)) (sg_le outside)).eqTrans
      (add_zero _)).eqSymm

theorem excess_step (p D k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] excess p D k D ≐ excess p D (succ k) D + val p (lcmu (quo D (succ k))) := by
  have past := lt_of_le_of_lt (le_trans (Division.quo_le_self (x := D) (Common.succ_pos k))
    (le_succ_self D)) (lt_pw hp.andE₁ (succ D))
  have bound := val_le_of_lt_pow hp past
  refine .eqTrans ?_ (congrAdd (.eqRefl _) (count_lt bound))
  refine PairedSum.sum_add_of ?_
  ipra_enter [_hi] using [subst_pairT,subst_val,lcmu,quo]
  exact excess_step_at _ _ _ _ (Fermat.prime_shift hp).wk

/-- Legendre's formula after removing an arbitrary prefix of the LCM factors. -/
theorem factorial (p D k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] layers p D k + excess p D k D ≐ val p (fact D) := by
  ipra_induct k using [subst_layers,subst_excess,subst_val,fact]
  · exact (congrAdd (sum_zero layerBody _) (excess_zero p D hp)).eqTrans (zero_add _)
  · ipra_step [ih] using [subst_layers,subst_excess,subst_val,fact]
    ipra_scope r _ Δ shifting [p,D]
    have paid := excess_step (Γ := Δ) p' D' r (Fermat.prime_shift hp).wk
    ipra_lc [Δ,r,p',D',Syn.shift] natEq (layers_succ (Γ := Δ) p' D' r) - natEq paid + natEq ih

/-- Every omitted power is at least `A`, so the quotients are at most `k`. -/
theorem excess_cut (p D k A N : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (paid : Γ ⊢[PRAAx] le D (A*k)) (inside : Γ ⊢[PRAAx] le A N) :
    Γ ⊢[PRAAx] excess p D k N ≐ excess p D k A := by
  refine sum_cut_at excessBody inside ?_
  ipra_enter [] with [hp,paid] using [subst_pairT]
  ipra_scope i _ Δ shifting [p,A]
  let e := succ (A'+i)
  have lower := le_trans (Γ := Δ) (le_add_right A' i) (le_succ_self (A'+i))
  have large := le_trans lower (le_of_lt (lt_pw hp e))
  have pos := pw_one_le (le_trans Common.one_le_two hp) e
  exact (excess_at _ _ _ _).eqTrans (Common.mul_cancel_le pos
    (le_trans (Division.mul_quo_le (Common.pos_of_one_le pos))
      (le_trans paid (mul_le_mul_right _ large))))

#print axioms factorial
#print axioms excess_cut

end LeanProofs.IPRA.AnalyticNumberTheory.FactorialLcm
