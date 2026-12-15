import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.Search
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # The first multiple of b among i, ia, ia², …

If b divides a^t, the search terminates by step t. Starting at a
positive index below ab, the first multiple of b has a quotient
not divisible by a. Otherwise cancellation gives an earlier hit. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports
open LeanProofs.IPRA.Search (mu search_found search_minimal)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_mul')

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def residueBody : PTm 2 :=
  rem (fstT (var 1) * pw (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1)))

def firstDivisiblePower (a b i t : PTm n) :=
  mu residueBody (succ t) (pairT i (pairT a b))

ipra_subst firstDivisiblePower [mu,subst_ap2,subst_pairT]

private theorem residue_at (a b i j : PTm n) :
    Γ ⊢[PRAAx] inst2 residueBody j (pairT i (pairT a b)) ≐ rem (i * pw a j) b := by
  simp only [residueBody,inst2,rem,pw,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,PTm.subst_mul,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair i (pairT a b),snd_pair i (pairT a b),fst_pair a b,snd_pair a b]
    using [subst_fstT,subst_sndT,rem,pw]

theorem first_divisible_power (a b i t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (cover : Γ ⊢[PRAAx] dvd b (pw a t)) :
    let e := firstDivisiblePower a b i t
    Γ ⊢[PRAAx] le e t ⋏ dvd b (i * pw a e) := by
  intro e
  have hit : Γ ⊢[PRAAx] inst2 residueBody t (pairT i (pairT a b)) ≐ zero :=
    (residue_at _ _ _ _).eqTrans ((congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans
      (dvd_mul' (Common.pos_of_one_le hb) i cover))
  have found := search_found (N := succ t) hit (le_refl _)
  exact .andI found.andE₂.andE₂ ((residue_at a b i e).eqSymm.eqTrans found.andE₂.andE₁)

theorem before_first_divisible_power (a b i t j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (firstDivisiblePower a b i t)) :
    Γ ⊢[PRAAx] neg (dvd b (i * pw a j)) :=
  .impI ((search_minimal hj).wk.impE ((residue_at a b i j).eqTrans .hyp0))

theorem first_divisible_quotient (a b i t : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] lt i (a*b)) (ne : Γ ⊢[PRAAx] neg (i ≐ zero))
    (cover : Γ ⊢[PRAAx] dvd b (pw a t)) :
    let e := firstDivisiblePower a b i t
    let w := quo (i * pw a e) b
    Γ ⊢[PRAAx] (i * pw a e ≐ b * w) ⋏ neg (dvd a w) := by
  intro e w
  have pos := Common.pos_of_one_le hb
  have eq : Γ ⊢[PRAAx] i * pw a e ≐ b * w := eq_of_dvd' pos (first_divisible_power a b i t hb cover).andE₂
  refine .andI eq ?_
  ipra_cases (zero_or_succ e) as [base,step] with [ha,pos,hi,ne,eq]
  · have atZero : (e ≐ zero) :: Γ ⊢[PRAAx] i ≐ b * w := by
      refine Prf.eqTrans ?_ eq
      ipra_rw [base,pw_zero] using [pw]
      exact (Common.mul_one_right _).eqSymm
    have bound := Order.lt_of_mul_lt_mul_left
      (lt_congr atZero (mul_comm a b) hi)
    have small := (Division.div_mod_of_lt (Common.pos_of_one_le ha) bound).andE₂
    refine .impI (ne.wk.impE (atZero.wk.eqTrans ?_))
    exact (congrMul (.eqRefl _) (small.wk.eqSymm.eqTrans .hyp0)).eqTrans (mul_zero _)
  · have below : _ ⊢[PRAAx] lt (pred e) e := le_congr (.eqRefl _) step.eqSymm (le_refl _)
    have earlier := before_first_divisible_power a b i t (pred e) below
    refine .impI (earlier.wk.impE (dvd_of_eq' pos.wk (w := quo w a) ?_))
    have fact := eq_of_dvd' (x := w) (Common.pos_of_one_le ha.wk) Prf.hyp0
    refine Common.mul_cancel_eq (Common.pos_of_one_le ha.wk) ?_
    refine Prf.eqTrans ?_ (eq.wk.eqTrans ((congrMul (.eqRefl b) fact).eqTrans ?_))
    · refine Prf.eqTrans ?_ (congrMul (.eqRefl i)
        ((congrAp2 powF step.wk (.eqRefl a)).eqTrans (pw_succ _ _))).eqSymm
      ipra_ring
    · ipra_ring

/-- At odd p, every dyadic factor 2^t divides (p−1)^t. -/
theorem dyadic_divides_pred_power (p t : PTm n) (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    Γ ⊢[PRAAx] dvd (pw two t) (pw (pred p) t) := by
  have split := (div_mod_at (x := p) (Γ := Γ) Common.two_pos).andE₁.eqTrans
    (congrAdd (.eqRefl _) odd)
  have eq := (congrPred (split.eqTrans (succ_eq_add_one _).eqSymm)).eqTrans (pred_succ _)
  exact dvd_of_eq' (Common.pos_of_one_le (pw_one_le Common.one_le_two t))
    ((congrAp2 powF (.eqRefl _) eq).eqTrans (pw_mul_bases _ _ _))

#print axioms dyadic_divides_pred_power
#print axioms first_divisible_quotient
#print axioms first_divisible_power
#print axioms before_first_divisible_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
