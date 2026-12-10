import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerOrder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiTwo
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtBijection
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.PrimitiveScaling

/-! Exact order of four in the original triadic place class. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendTriadicGenerator

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (prime_three)
open LeanProofs.IPRA.AnalyticNumberTheory.RSA (pw_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides (order_dvd_of_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one dvd_le')
open LeanProofs.IPRA.Foundations.PrimitiveScaling (gcd_congr')
open BehrendPrimePowerOrder (exact_order)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev three : PTm n := num 3
private abbrev four : PTm n := two*two

def level (j : PTm n) : PTm n := three*pw three j

ipra_subst level [PTm.subst_mul,subst_ap2,PTm.subst_num]

private theorem one_le_three : Γ ⊢[PRAAx] le one (three : PTm n) := Common.one_le_succ two

private theorem two_le_three : Γ ⊢[PRAAx] le two (three : PTm n) := le_succ_self two

private theorem level_le (j : PTm n) : Γ ⊢[PRAAx] le three (level j) := by
  unfold level; ipra_le 3 * sl (pw_one_le (Γ := Γ) one_le_three j)

private theorem level_pos (j : PTm n) : Γ ⊢[PRAAx] level j ≐ succ (pred (level j)) :=
  Common.pos_of_one_le (le_trans one_le_three (level_le j))

theorem level_power (j : PTm n) : Γ ⊢[PRAAx] level j ≐ pw three (succ j) :=
  (mul_comm (three : PTm n) (pw three j)).eqTrans (pw_succ three j).eqSymm

private theorem level_succ (j : PTm n) : Γ ⊢[PRAAx] level (succ j) ≐ three*level j := by
  unfold level; have h := natEq (pw_succ (Γ := Γ) (three : PTm n) j); ipra_lc 3 * h

private theorem residue_of_witness (j x u : PTm n)
    (witness : Γ ⊢[PRAAx] x ≐ one+level j*(one+three*u)) :
    Γ ⊢[PRAAx] rem x (three*level j) ≐ one+level j := by
  let P := level j
  have large : Γ ⊢[PRAAx] le one P := le_trans one_le_three (level_le j)
  exact (div_mod_unique_at (Common.pos_of_one_le (Common.one_le_mul _ _ one_le_three large))
    (show Γ ⊢[PRAAx] x ≐ (three*P)*u+(one+P) by ipra_lc natEq witness)
    (by change _ ⊢[PRAAx] le (succ (one+P)) (three*P); ipra_le 2 * sl large)).andE₂

private theorem witness_of_residue (j x : PTm n)
    (residue : Γ ⊢[PRAAx] rem x (three*level j) ≐ one+level j) :
    Γ ⊢[PRAAx] x ≐ one+level j*(one+three*quo x (three*level j)) := by
  have read := (LeanProofs.IPRA.div_mod_at (x := x)
    (Common.pos_of_one_le (Common.one_le_mul _ _ one_le_three (le_trans one_le_three (level_le (Γ := Γ) j))))).andE₁
  ipra_lc natEq read + natEq residue

private theorem cube (x : PTm n) : Γ ⊢[PRAAx] pw x three ≐ (x*x)*x :=
  (pw_succ x two).eqTrans (congrMul
    ((pw_succ x one).eqTrans (congrMul (Common.pw_one x) (.eqRefl x))) (.eqRefl x))

private theorem cube_step (j : PTm n)
    (prev : Γ ⊢[PRAAx] rem (pw four (pw three j)) (three*level j) ≐ one+level j) :
    Γ ⊢[PRAAx] rem (pw four (pw three (succ j))) (three*level (succ j)) ≐ one+level (succ j) := by
  let x := pw four (pw three j); let q := quo x (three*level j); let C := one+three*q
  let D := pw three j; let Q := q+D*C*C+D*D*C*C*C
  have read : Γ ⊢[PRAAx] x ≐ one+level j*C := witness_of_residue j x prev
  have expansion : Γ ⊢[PRAAx] ((one+level j*C)*(one+level j*C))*(one+level j*C) ≐
      one+(three*level j)*(one+three*Q) := by dsimp only [Q,D,C,level]; ipra_ring
  exact residue_of_witness (succ j) _ Q
    (((congrPw (.eqRefl four) (pw_succ three j)).eqTrans
      ((pw_mul four (pw three j) three).eqSymm.eqTrans (cube x))).eqTrans
      ((congrMul (congrMul read read) read).eqTrans
        (expansion.eqTrans (congrAdd (.eqRefl one) (congrMul (level_succ j).eqSymm (.eqRefl _))))))

/-- Repeated cubing preserves the exact first nonzero triadic bit
above one. -/
theorem repeated_cube_residue (j : PTm n) :
    Γ ⊢[PRAAx] rem (pw four (pw three j)) (three*level j) ≐ one+level j := by
  let P : Fm PTm (n+1) :=
    rem (pw four (pw three (var 0))) (three*level (var 0)) ≐ one+level (var 0)
  ipra_qfind_at j with P [P,subst_level,subst_ap2,PTm.subst_add,PTm.subst_mul,PTm.subst_num,PTm.subst_succ]
  · refine residue_of_witness zero _ zero
      (((congrPw (.eqRefl (four : PTm n)) (pw_zero (Γ := Γ) three)).eqTrans (Common.pw_one _)).eqTrans ?_)
    unfold level
    ipra_lc -3 * natEq (pw_zero (Γ := Γ) (three : PTm n))
  · exact cube_step (var 0) Prf.hyp0

private theorem power_at_level (j : PTm n) :
    Γ ⊢[PRAAx] rem (pw four (pw three j)) (level j) ≐ rem one (level j) :=
  (congrAp2 remF (witness_of_residue j _ (repeated_cube_residue j)) (.eqRefl (level j))).eqTrans
    (LeanProofs.IPRA.Division.div_mod_add_mul (x := one) (level_pos j)).andE₂

private theorem preceding_nontrivial (j : PTm n) :
    Γ ⊢[PRAAx] neg (rem (pw four (pw three j)) (level (succ j)) ≐ rem one (level (succ j))) := by
  refine .impI ?_
  have contra : _ ⊢[PRAAx] one+level j ≐ one :=
    ((congrAp2 remF (.eqRefl _) (level_succ (Γ := Γ) j)).eqTrans (repeated_cube_residue j)).wk.eqSymm.eqTrans
      (Prf.hyp0.eqTrans (rem_small (level_pos (succ j)) (le_trans two_le_three (level_le (succ j)))).wk)
  exact succ_ne_zero ((level_pos (Γ := Γ) j).wk.eqSymm.eqTrans (by ipra_lc natEq contra))

theorem four_coprime (j : PTm n) : Γ ⊢[PRAAx] gcd four (level j) ≐ one := by
  have h3 : Γ ⊢[PRAAx] (three : PTm n) ≐ succ (pred three) := Common.succ_pos two
  have h4 : Γ ⊢[PRAAx] (four : PTm n) ≐ succ (pred four) :=
    Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two)
  have r : Γ ⊢[PRAAx] rem four three ≐ one :=
    (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] (four : PTm n) ≐ one+three*one) (.eqRefl three)).eqTrans
      ((LeanProofs.IPRA.Division.div_mod_add_mul (x := one) (k := one) h3).andE₂.eqTrans
        (rem_small h3 two_le_three))
  exact (gcd_congr' (.eqRefl four) (level_power j)).eqTrans
    (coprime_pow h4 (gcd_comm_one h4 (gcd_prime prime_three (.impI (succ_ne_zero (r.wk.eqSymm.eqTrans Prf.hyp0)))))
      (succ j))

/-- The order of four modulo (3^{j+1}) is exactly (3^j). -/
theorem four_order (j : PTm n) : Γ ⊢[PRAAx] ord four (level j) ≐ pw three j := by
  apply exact_order three four (level j) j prime_three (level_pos j) (four_coprime j) (power_at_level j)
  refine .impI (.impI ?_)
  have modEq : le one j :: Γ ⊢[PRAAx] level j ≐ level (succ (pred j)) :=
    congrMul (.eqRefl three) (congrPw (.eqRefl three) (Common.pos_of_one_le Prf.hyp0))
  exact .impE (preceding_nontrivial (Γ := Γ) (pred j)).wk.wk
    ((congrAp2 remF (.eqRefl _) modEq.wk.eqSymm).eqTrans
      (Prf.hyp0.eqTrans (congrAp2 remF (.eqRefl one) modEq.wk)))

/-- A positive exponent giving the trivial residue of four is at
least (3^j). -/
theorem four_power_lower (j i : PTm n) (iPos : Γ ⊢[PRAAx] le one i)
    (eq : Γ ⊢[PRAAx] rem (pw four i) (level j) ≐ rem one (level j)) :
    Γ ⊢[PRAAx] le (pw three j) i :=
  dvd_le' (Common.pos_of_one_le (pw_one_le one_le_three j))
    (dvd_congr_left (four_order j) (order_dvd_of_pow (four_coprime j) (level_pos j) eq))
    (Common.pos_of_one_le iPos)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendTriadicGenerator
