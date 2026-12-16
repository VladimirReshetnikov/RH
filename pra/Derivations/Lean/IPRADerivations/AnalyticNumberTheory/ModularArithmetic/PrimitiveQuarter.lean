import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction
import IPRADerivations.Foundations.NumeralPrimes

/-! # A fourth root of unity at variable prime-power precision

For p congruent to one modulo four, take the quarter power of
the primitive Teichmüller lift. Its square differs from one by
a unit. All witnesses are arithmetic terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quarter_index (p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) :
    let j := quo p (num 4)
    Γ ⊢[PRAAx] pred p ≐ j * two * two ⋏ le one j := by
  intro j
  have pos : Γ ⊢[PRAAx] (num 4 : PTm n) ≐ succ (num 3) := .eqRefl _
  have split : Γ ⊢[PRAAx] p ≐ succ (j * two * two) := by
    refine (div_mod_at (x := p) pos).andE₁.eqTrans ((congrAdd (.eqRefl _) mod4).eqTrans ?_)
    unfold j
    ipra_ring
  refine .andI (succ_inj ((prime_eq_succ_pred hp).eqSymm.eqTrans split)) ?_
  refine OrderTactics.one_le_of_ne_zero (.impI ?_)
  have hz : (j ≐ zero) :: Γ ⊢[PRAAx] j ≐ zero := .hyp0
  have eq := split.wk.eqTrans (congrSucc (mul_eq_zero_of_left (b := two) (mul_eq_zero_of_left (b := two) hz)))
  exact lt_irrefl one _ (le_congr (.eqRefl _) eq hp.andE₁.wk)

theorem primitive_half_nontrivial (p k t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le one t) (half : Γ ⊢[PRAAx] pred p ≐ t * two) :
    Γ ⊢[PRAAx] neg (rem (pw (teichmullerPower p k (primitiveSeed p)) t) p ≐ one) := by
  have test := (primitive_seed p hp).andE₂
  ipra_specialize test at t as row using [pw,rem]
  have small : Γ ⊢[PRAAx] lt t (pred (pw p one)) := by
    have eq := (congrPred (pw_one p)).eqTrans half
    exact lt_congr (Common.mul_one_right _) eq.eqSymm (Order.mul_lt_mul_left ht (le_refl two))
  have ne : Γ ⊢[PRAAx] neg (t ≐ zero) :=
    .impI (lt_irrefl zero _ (le_congr (.eqRefl _) Prf.hyp0 ht.wk))
  refine .impI (((row.impE small).impE ne).wk.impE ?_)
  exact (teichmuller_residue p k _ hp.wk).eqSymm.eqTrans
    ((congrAp2 remF (teichmuller_power p k _ _) (.eqRefl _)).eqTrans Prf.hyp0)

def primitiveQuarter (p k : PTm n) :=
  pw (teichmullerPower p k (primitiveSeed p)) (quo p (num 4))

theorem primitive_quarter (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) (hk : Γ ⊢[PRAAx] le one k) :
    let x := primitiveQuarter p k
    let q := pw p k
    Γ ⊢[PRAAx] rem (x*x*(x*x)) q ≐ rem one q ⋏ neg (dvd p (x*x+pred q)) := by
  intro x q
  let j := quo p (num 4)
  let g := teichmullerPower p k (primitiveSeed p)
  have idx := quarter_index p hp mod4
  have sq : Γ ⊢[PRAAx] x*x ≐ pw g (j*two) :=
    (Common.pw_two x).eqSymm.eqTrans (pw_pow g j two)
  have period := teichmuller_unit p k _ hp hk (primitive_seed p hp).andE₁
  refine .andI ?_ ?_
  · have four := (Common.pw_two (x*x)).eqSymm.eqTrans
      ((congrAp2 powF (.eqRefl two) sq).eqTrans (pw_pow g (j*two) two))
    refine (congrAp2 remF four (.eqRefl _)).eqTrans ?_
    ipra_rw [← idx.andE₁] using [rem,pw]
    exact period
  have neg := primitive_half_nontrivial p k (j*two) hp
    (Common.one_le_mul _ _ idx.andE₂ Common.one_le_two) idx.andE₁
  have div := base_divides_power p k hp.andE₁ hk
  have hq := Common.pos_of_two_le (le_trans hp.andE₁ (le_base_pw hk))
  have sum : Γ ⊢[PRAAx] one + pred q ≐ q := by
    refine Prf.eqTrans ?_ hq.eqSymm
    ipra_ring
  refine .impI (neg.wk.impE ?_)
  refine (congrAp2 remF sq.wk.eqSymm (.eqRefl _)).eqTrans ?_
  refine (rem_of_balanced_add (prime_eq_succ_pred hp.wk) (.eqRefl (x*x+pred q)) sum.wk
    (.eqRefl _) (Prf.hyp0.eqTrans div.wk.eqSymm)).eqTrans ?_
  exact Euler.rem_small hp.andE₁.wk hp.andE₁.wk

theorem quarter_prime_bounds (p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) :
    Γ ⊢[PRAAx] rem p two ≐ one ⋏ lt (num 3) p := by
  let j := quo p (num 4)
  have idx := quarter_index p hp mod4
  have split : Γ ⊢[PRAAx] p ≐ succ (j*two*two) :=
    (prime_eq_succ_pred hp).eqTrans (congrSucc idx.andE₁)
  have eq : Γ ⊢[PRAAx] p ≐ two * (j*two) + one := split.eqTrans (by ipra_ring)
  refine .andI (LeanProofs.IPRA.Combinatorics.LegendreDigits.dmu Common.two_pos eq (le_refl two)).andE₂ ?_
  have large := mul_le_mul_right two (mul_le_mul_right two idx.andE₂)
  have four : Γ ⊢[PRAAx] one*two*two ≐ num 4 := by ipra_ring
  exact le_trans (le_congr four (.eqRefl _) large) (le_congr (.eqRefl _) split.eqSymm (le_of_lt (le_refl _)))

#print axioms quarter_prime_bounds
#print axioms quarter_index
#print axioms primitive_half_nontrivial
#print axioms primitive_quarter

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
