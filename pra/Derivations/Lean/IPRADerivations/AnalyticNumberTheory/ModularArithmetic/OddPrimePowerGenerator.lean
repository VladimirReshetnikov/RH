import IPRADerivations.Algebra.PowerDifference
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.AdditiveCancellation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerOrder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! # Orders of `1 + p` modulo powers of any odd prime `p`

For any odd prime `p ≥ 3`, raising `1 + p` to successive `p`-th powers raises
the `p`-adic valuation of the difference from `1` by exactly one at each step.
Thus `1 + p` has exact multiplicative order `p^j` modulo `p^(j+1)` for every `j`.
The proof uses only the geometric-sum factorization `PowerDifference.geom_sum`
and elementary congruences modulo `p^2` (no binomial coefficients required). -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.OddPrimePowerGenerator

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd gd_zero gd_succ geom_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_mul_left coprime_one coprime_pow_right eq_of_dvd')
open LeanProofs.IPRA.Foundations.ChineseRemainder
  (rem_mul_congr_both rem_of_balanced_add)
open PrimePowerOrder

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The modulus `p^(j+1) = p * p^j`. -/
def level (p j : PTm n) : PTm n := p * pw p j

ipra_subst level [PTm.subst_mul, subst_ap2]

theorem level_power (p j : PTm n) : Γ ⊢[PRAAx] level p j ≐ pw p (succ j) :=
  (mul_comm p (pw p j)).eqTrans (pw_succ p j).eqSymm

theorem level_succ (p j : PTm n) : Γ ⊢[PRAAx] level p (succ j) ≐ p * level p j :=
  congrMul (.eqRefl p) (level_power p j).eqSymm

private theorem level_ge_base (p j : PTm n) (hp1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le p (level p j) := by
  unfold level
  exact le_congr (Common.mul_one_right p) (.eqRefl _) (mul_le_mul_left p (pw_one_le hp1 j))

private theorem one_lt_level (p j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt one (level p j) :=
  le_trans hp (level_ge_base p j (le_trans Common.one_le_two hp))

/-- Every prime different from `2` is at least `3`. -/
theorem three_le_of_prime_ne_two {p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hne : Γ ⊢[PRAAx] neg (p ≐ two)) :
    Γ ⊢[PRAAx] le (succ two) p := by
  refine .orE (lt_or_eq_of_le hp.andE₁) Prf.hyp0 ?_
  exact .botE _ (hne.wk.impE Prf.hyp0.eqSymm)

/-- Every prime `p ≥ 3` is odd (`rem p 2 = 1`). -/
theorem odd_of_prime_ge_three {p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] rem p two ≐ one := by
  have sm : Γ ⊢[PRAAx] lt (rem p two) two := (div_mod_at (Γ := Γ) (x := p) Common.two_pos).andE₂
  refine .orE (zero_or_succ (rem p two)) ?_ ?_
  · have hdiv : ((rem p two ≐ zero) :: Γ) ⊢[PRAAx] dvd two p := Prf.hyp0
    have h2lt : ((rem p two ≐ zero) :: Γ) ⊢[PRAAx] lt two p := h3.wk
    have hnot : ((rem p two ≐ zero) :: Γ) ⊢[PRAAx] neg (dvd two p) := by
      have hall := Prf.wk (ψ := rem p two ≐ zero) (hp.andE₂.allE two)
      have hall' : ((rem p two ≐ zero) :: Γ) ⊢[PRAAx] le two two ⟶ lt two p ⟶ neg (dvd two p) := by
        simpa only [neg, dvd, rem, two, one, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq,
          subst_le, subst_lt, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hall
      exact (hall'.impE (le_refl two)).impE h2lt
    exact .botE _ (hnot.impE hdiv)
  · exact le_antisymm (Order.le_of_lt_succ sm.wk) (Common.one_le_of_pos Prf.hyp0)

/-- If `p` is odd then `gcd (p * p) 2 = 1`. -/
theorem coprime_two_sq_of_odd {p : PTm n}
    (hodd : Γ ⊢[PRAAx] rem p two ≐ one) :
    Γ ⊢[PRAAx] gcd (p * p) two ≐ one := by
  have hg : Γ ⊢[PRAAx] gcd p two ≐ one :=
    (Gcd.gcd_rem p two).eqSymm.eqTrans
      ((Gcd.congrGcd hodd (.eqRefl two)).eqTrans (Gcd.coprime_symm (coprime_one two)))
  exact coprime_mul_left hg hg

private theorem pred_step_ident (i : PTm n) :
    Γ ⊢[PRAAx] i * pred i + two * i ≐ succ i * pred (succ i) := by
  ipra_cases (zero_or_succ i) as [h0, hs]
  · ipra_rw [h0, pred_zero, pred_succ]
    ipra_ring
  · ipra_rw [hs, pred_succ, pred_succ]
    ipra_ring

private theorem gd_ge_index (x i : PTm n) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le i (gd x one i) := by
  let P : Fm PTm (n + 1) := le (var 0) (gd (Syn.shift x) one (var 0))
  ipra_qfind_at i with P [P, subst_le, subst_ap2, subst_pairT, PTm.subst_num]
  · exact zero_le _
  · have hstep : (P :: Γ.map Fm.shift) ⊢[PRAAx]
        gd (Syn.shift x) one (succ (var 0)) ≐ Syn.shift x * gd (Syn.shift x) one (var 0) + pw one (var 0) :=
      gd_succ (Syn.shift x) one (var 0)
    have hmul : (P :: Γ.map Fm.shift) ⊢[PRAAx] le (var 0) (Syn.shift x * gd (Syn.shift x) one (var 0)) :=
      le_congr (one_mul (var 0)) (.eqRefl _)
        (le_mul_mono (Prf.wk (by simpa only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, PTm.subst_num, Syn.shift] using Prf.shift hx)) Prf.hyp0)
    have hone : (P :: Γ.map Fm.shift) ⊢[PRAAx] le one (pw one (var 0)) :=
      le_congr (.eqRefl one) (Order.pw_one_base (var 0)).eqSymm (le_refl one)
    have hadd := add_le_add₂ hmul hone
    exact le_congr (succ_eq_add_one (var 0)).eqSymm hstep.eqSymm hadd

private theorem two_mul_gd_one_add_mul_rem (p z i : PTm n)
    (hp1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem (two * gd (one + p * z) one i) (p * p) ≐
      rem (two * i + i * pred i * (p * z)) (p * p) := by
  have hpp : Γ ⊢[PRAAx] p * p ≐ succ (pred (p * p)) :=
    Common.pos_of_one_le (Common.one_le_mul p p hp1 hp1)
  let Q : Fm PTm (n + 1) :=
    rem (two * gd (one + Syn.shift p * Syn.shift z) one (var 0)) (Syn.shift p * Syn.shift p) ≐
      rem (two * var 0 + var 0 * pred (var 0) * (Syn.shift p * Syn.shift z)) (Syn.shift p * Syn.shift p)
  ipra_qfind_at i with Q [Q, rem, subst_ap2, subst_pairT, PTm.subst_pred, PTm.subst_add,
    PTm.subst_mul, PTm.subst_num]
  · refine (rem_of_eq ((congrMul (.eqRefl two) (gd_zero (one + p * z) one)).eqTrans (mul_zero two))).eqTrans ?_
    exact rem_of_eq (by ipra_ring : _ ⊢[PRAAx] zero ≐ two * zero + zero * pred zero * (p * z))
  · let Δ := Q :: Γ.map Fm.shift
    let P := Syn.shift p
    let Z := Syn.shift z
    let j : PTm (n + 1) := var 0
    let G := gd (one + P * Z) one j
    have ih : Δ ⊢[PRAAx] rem (two * G) (P * P) ≐ rem (two * j + j * pred j * (P * Z)) (P * P) := Prf.hyp0
    have hpp' : Δ ⊢[PRAAx] P * P ≐ succ (pred (P * P)) :=
      Prf.wk (by simpa only [P, Syn.shift, Fm.shift, Fm.subst_eq, PTm.subst_mul, PTm.subst_pred, ConciseIPRA.PTm.subst_succ] using Prf.shift hpp)
    have hstep : Δ ⊢[PRAAx] two * gd (one + P * Z) one (succ j) ≐
        (two * G + (P * Z) * (two * G)) + two := by
      have hg := gd_succ (Γ := Δ) (one + P * Z) one j
      have hpw : Δ ⊢[PRAAx] pw one j ≐ one := Order.pw_one_base j
      ipra_lc 2 * natEq hg + 2 * natEq hpw
    have hmul : Δ ⊢[PRAAx] rem ((P * Z) * (two * G)) (P * P) ≐
        rem ((P * Z) * (two * j + j * pred j * (P * Z))) (P * P) :=
      rem_mul_congr_both hpp' (.eqRefl _) ih
    have hsum1 := Division.rem_add_congr_all (Division.rem_add_congr_all ih hmul) (.eqRefl (rem two (P * P)))
    have hdrop : Δ ⊢[PRAAx]
        (two * j + j * pred j * (P * Z)) + (P * Z) * (two * j + j * pred j * (P * Z)) + two ≐
        ((j * pred j + two * j) * (P * Z) + two * succ j) + (P * P) * (j * pred j * Z * Z) := by
      ipra_ring
    have hident := pred_step_ident (Γ := Δ) j
    have hfin : Δ ⊢[PRAAx] (j * pred j + two * j) * (P * Z) + two * succ j ≐
        two * succ j + succ j * pred (succ j) * (P * Z) := by
      ipra_lc natEq hident * 𝔞 (P * Z)
    exact (rem_of_eq hstep).eqTrans
      (hsum1.eqTrans ((rem_of_eq hdrop).eqTrans
        ((Division.rem_add_mul _ (P * P) _).eqTrans (rem_of_eq hfin))))

private theorem gd_one_add_mul_odd_prime {p z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] gd (one + p * z) one p ≐
      p * (one + p * quo (monus (gd (one + p * z) one p) p) (p * p)) := by
  let G := gd (one + p * z) one p
  let d := monus G p
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp.andE₁
  have hpp : Γ ⊢[PRAAx] p * p ≐ succ (pred (p * p)) :=
    Common.pos_of_one_le (Common.one_le_mul p p hp1 hp1)
  have hGge : Γ ⊢[PRAAx] le p G := gd_ge_index (one + p * z) p (le_add_right one (p * z))
  have hGeq : Γ ⊢[PRAAx] G ≐ p + d := eq_add_of_le hGge
  have hodd := odd_of_prime_ge_three hp h3
  have hp_split : Γ ⊢[PRAAx] p ≐ succ (two * quo p two) :=
    ((div_mod_eq p two).eqTrans (congrAdd (.eqRefl _) hodd)).eqTrans (succ_eq_add_one _).eqSymm
  have hpred_even : Γ ⊢[PRAAx] pred p ≐ two * quo p two :=
    (congrPred hp_split).eqTrans (pred_succ _)
  have hbase_rem := two_mul_gd_one_add_mul_rem p z p hp1
  have hrhs_drop : Γ ⊢[PRAAx] two * p + p * pred p * (p * z) ≐
      two * p + (p * p) * (two * quo p two * z) := by
    ipra_lc 𝔞 p * natEq hpred_even * 𝔞 (p * z)
  have hrem_eq : Γ ⊢[PRAAx] rem (two * p + two * d) (p * p) ≐ rem (two * p) (p * p) :=
    (rem_of_eq (by ipra_lc 2 * natEq hGeq.eqSymm)).eqTrans
      (hbase_rem.eqTrans ((rem_of_eq hrhs_drop).eqTrans (Division.rem_add_mul (two * p) (p * p) _)))
  have h2d_zero : Γ ⊢[PRAAx] rem (two * d) (p * p) ≐ zero := by
    have hbal := rem_of_balanced_add hpp
      (x := two * d) (a := two * p) (b := two * p + two * d)
      (y := zero) (c := two * p) (e := two * p)
      (add_comm (two * d) (two * p)) (zero_add (two * p)) (.eqRefl _) hrem_eq
    exact hbal.eqTrans (rem_zero (p * p))
  have hdvd_2d : Γ ⊢[PRAAx] dvd (p * p) (two * d) := h2d_zero
  have hdvd_d : Γ ⊢[PRAAx] dvd (p * p) d :=
    Gcd.gauss (coprime_two_sq_of_odd hodd) hdvd_2d
  have hdeq : Γ ⊢[PRAAx] d ≐ (p * p) * quo d (p * p) := eq_of_dvd' hpp hdvd_d
  change Γ ⊢[PRAAx] G ≐ p * (one + p * quo d (p * p))
  ipra_lc natEq hGeq + natEq hdeq

private theorem repeated_step (p j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (prev : Γ ⊢[PRAAx] rem (pw (one + p) (pw p j)) (p * level p j) ≐ one + level p j) :
    Γ ⊢[PRAAx] rem (pw (one + p) (pw p (succ j))) (p * level p (succ j)) ≐ one + level p (succ j) := by
  let g := one + p
  let x := pw g (pw p j)
  let q := quo x (p * level p j)
  let C := one + p * q
  let z := pw p j * C
  let u := quo (monus (gd (one + p * z) one p) p) (p * p)
  have hread : Γ ⊢[PRAAx] x ≐ one + level p j * C := witness_of_residue prev
  have hx_eq : Γ ⊢[PRAAx] x ≐ one + p * z :=
    hread.eqTrans (by unfold level z; ipra_ring)
  have hG : Γ ⊢[PRAAx] gd x one p ≐ p * (one + p * u) := by
    have hgd := gd_one_add_mul_odd_prime (z := z) hp h3
    ipra_rw [hx_eq] using [subst_ap2, subst_pairT]
    exact hgd
  have hgs : Γ ⊢[PRAAx] pw x p + gd x one p ≐ one + x * gd x one p := geom_sum x p
  have hpow : Γ ⊢[PRAAx] pw x p ≐ one + (level p j * C) * gd x one p := by
    have hcancel : Γ ⊢[PRAAx] (one + (level p j * C) * gd x one p) + gd x one p ≐
        one + x * gd x one p := by
      ipra_lc -natEq hread * 𝔞 (gd x one p)
    exact add_right_cancel (hgs.eqTrans hcancel.eqSymm)
  have hxp_eq : Γ ⊢[PRAAx] pw x p ≐ one + level p (succ j) * (one + p * (q + u + p * q * u)) := by
    have h1 := hpow.eqTrans (congrAdd (.eqRefl one) (congrMul (.eqRefl (level p j * C)) hG))
    have h2 : Γ ⊢[PRAAx] one + (level p j * C) * (p * (one + p * u)) ≐
        one + (p * level p j) * (one + p * (q + u + p * q * u)) := by
      dsimp only [C]; ipra_ring
    exact h1.eqTrans (h2.eqTrans (congrAdd (.eqRefl one) (congrMul (level_succ p j).eqSymm (.eqRefl _))))
  have hpow_idx : Γ ⊢[PRAAx] pw g (pw p (succ j)) ≐ pw x p :=
    (congrPw (.eqRefl g) (pw_succ p j)).eqTrans (pw_pow g (pw p j) p).eqSymm
  exact residue_of_witness (q + u + p * q * u) hp.andE₁ (one_lt_level p (succ j) hp.andE₁)
    (hpow_idx.eqTrans hxp_eq)

/-- Raising `1 + p` to the `p^j`-th power gives exact residue `1 + p^(j+1)`
modulo `p^(j+2)` for every odd prime `p` and every `j`. -/
theorem repeated_power_residue (p j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] rem (pw (one + p) (pw p j)) (p * level p j) ≐ one + level p j := by
  let P : Fm PTm (n + 1) :=
    rem (pw (one + Syn.shift p) (pw (Syn.shift p) (var 0)))
      (Syn.shift p * level (Syn.shift p) (var 0)) ≐ one + level (Syn.shift p) (var 0)
  ipra_qfind_at j with P [P, subst_level, subst_ap2, PTm.subst_add, PTm.subst_mul,
    PTm.subst_num, PTm.subst_succ]
  · refine residue_of_witness zero hp.andE₁ (one_lt_level p zero hp.andE₁) ?_
    have h1 : Γ ⊢[PRAAx] pw (one + p) (pw p zero) ≐ one + p :=
      (congrPw (.eqRefl (one + p)) (pw_zero p)).eqTrans (Common.pw_one (one + p))
    exact h1.eqTrans (by unfold level; ipra_lc -𝔞 p * natEq (pw_zero p))
  · have hp' : (P :: Γ.map Fm.shift) ⊢[PRAAx] prime (Syn.shift p) :=
      Prf.wk (by simpa only [Syn.shift, Fm.shift, Fermat.subst_prime] using Prf.shift hp)
    have h3' : (P :: Γ.map Fm.shift) ⊢[PRAAx] le (succ two) (Syn.shift p) :=
      Prf.wk (by simpa only [Syn.shift, Fm.shift, subst_le, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, PTm.subst_num] using Prf.shift h3)
    exact repeated_step (Syn.shift p) (var 0) hp' h3' Prf.hyp0

/-- `(1 + p)^(p^j) ≡ 1 (mod p^(j+1))`. -/
theorem power_at_level (p j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] rem (pw (one + p) (pw p j)) (level p j) ≐ rem one (level p j) :=
  rem_one_of_residue (repeated_power_residue p j hp h3)

/-- `(1 + p)^(p^j) ≢ 1 (mod p^(j+2))`. -/
theorem preceding_power_nontrivial (p j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] neg (rem (pw (one + p) (pw p j)) (level p (succ j)) ≐
      rem one (level p (succ j))) :=
  nontrivial_of_residue (one_lt_level p (succ j) hp.andE₁)
    (le_of_lt (one_lt_level p j hp.andE₁)) (level_succ p j)
    (repeated_power_residue p j hp h3)

/-- `1 + p` is coprime to `p^(j+1)` for every `p` and `j`. -/
theorem one_add_prime_coprime (p j : PTm n) :
    Γ ⊢[PRAAx] gcd (one + p) (level p j) ≐ one :=
  (Gcd.congrGcd (.eqRefl (one + p)) (level_power p j)).eqTrans
    (coprime_pow_right (Gcd.coprime_of_one_add_mul (u := one) (by ipra_ring)) (succ j))

/-- The multiplicative order of `1 + p` modulo `p * p^j` is `p^j` for every odd prime `p`. -/
theorem one_add_prime_order (p j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] ord (one + p) (level p j) ≐ pw p j := by
  refine exact_order_of_residues hp (one_lt_level p j hp.andE₁)
    (le_of_lt (one_lt_level p (pred j) hp.andE₁)) (one_add_prime_coprime p j)
    (repeated_power_residue p j hp h3) (repeated_power_residue p (pred j) hp h3) (.impI ?_)
  exact (congrMul (.eqRefl p) (congrPw (.eqRefl p) (Common.pos_of_one_le Prf.hyp0))).eqTrans
    (level_succ p (pred j))

/-- The multiplicative order of `1 + p` modulo `p^(j+1)` is `p^j` for every odd prime `p`. -/
theorem one_add_prime_order_pw (p j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] ord (one + p) (pw p (succ j)) ≐ pw p j := by
  ipra_rw [← level_power p j] using [ord]
  exact one_add_prime_order p j hp h3

#print axioms level_power
#print axioms level_succ
#print axioms three_le_of_prime_ne_two
#print axioms odd_of_prime_ge_three
#print axioms coprime_two_sq_of_odd
#print axioms repeated_power_residue
#print axioms power_at_level
#print axioms preceding_power_nontrivial
#print axioms one_add_prime_coprime
#print axioms one_add_prime_order
#print axioms one_add_prime_order_pw

end LeanProofs.IPRA.AnalyticNumberTheory.OddPrimePowerGenerator
