import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerOrder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiTwo

/-! # The order of four modulo powers of three -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.TriadicGenerator

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (prime_three)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right)
open PrimePowerOrder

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

private theorem level_succ (j : PTm n) : Γ ⊢[PRAAx] level (succ j) ≐ three*level j :=
  congrMul (.eqRefl three) (level_power j).eqSymm

private theorem cube (x : PTm n) : Γ ⊢[PRAAx] pw x three ≐ (x*x)*x :=
  (pw_succ x two).eqTrans (congrMul (Common.pw_two x) (.eqRefl x))

private theorem cube_step (j : PTm n)
    (prev : Γ ⊢[PRAAx] rem (pw four (pw three j)) (three*level j) ≐ one+level j) :
    Γ ⊢[PRAAx] rem (pw four (pw three (succ j))) (three*level (succ j)) ≐ one+level (succ j) := by
  let x := pw four (pw three j); let q := quo x (three*level j); let C := one+three*q
  let D := pw three j; let Q := q+D*C*C+D*D*C*C*C
  have read : Γ ⊢[PRAAx] x ≐ one+level j*C := witness_of_residue prev
  have expansion : Γ ⊢[PRAAx] ((one+level j*C)*(one+level j*C))*(one+level j*C) ≐
      one+(three*level j)*(one+three*Q) := by dsimp only [Q,D,C,level]; ipra_ring
  exact residue_of_witness Q two_le_three (le_trans two_le_three (level_le (succ j)))
    (((congrPw (.eqRefl four) (pw_succ three j)).eqTrans
      ((pw_pow four (pw three j) three).eqSymm.eqTrans (cube x))).eqTrans
      ((congrMul (congrMul read read) read).eqTrans
        (expansion.eqTrans (congrAdd (.eqRefl one) (congrMul (level_succ j).eqSymm (.eqRefl _))))))

/-- The first nonzero ternary digit of `4^(3^j) − 1` is one at position `j+1`. -/
theorem repeated_cube_residue (j : PTm n) :
    Γ ⊢[PRAAx] rem (pw four (pw three j)) (three*level j) ≐ one+level j := by
  let P : Fm PTm (n+1) :=
    rem (pw four (pw three (var 0))) (three*level (var 0)) ≐ one+level (var 0)
  ipra_qfind_at j with P [P,subst_level,subst_ap2,PTm.subst_add,PTm.subst_mul,PTm.subst_num,PTm.subst_succ]
  · refine residue_of_witness zero two_le_three (le_trans two_le_three (level_le zero))
      (((congrPw (.eqRefl (four : PTm n)) (pw_zero (Γ := Γ) three)).eqTrans (Common.pw_one _)).eqTrans ?_)
    unfold level
    ipra_lc -3 * natEq (pw_zero (Γ := Γ) (three : PTm n))
  · exact cube_step (var 0) Prf.hyp0

theorem four_coprime (j : PTm n) : Γ ⊢[PRAAx] gcd four (level j) ≐ one :=
  (Gcd.congrGcd (.eqRefl four) (level_power j)).eqTrans
    (coprime_pow_right (Gcd.coprime_of_one_add_mul (u := one) (by ipra_ring)) (succ j))

/-- The order of four modulo `3^(j+1)` is exactly `3^j`. -/
theorem four_order (j : PTm n) : Γ ⊢[PRAAx] ord four (level j) ≐ pw three j := by
  refine exact_order_of_residues prime_three (le_trans two_le_three (level_le j))
    (le_trans one_le_three (level_le (pred j))) (four_coprime j)
    (repeated_cube_residue j) (repeated_cube_residue (pred j)) (.impI ?_)
  exact (congrMul (.eqRefl three) (congrPw (.eqRefl three) (Common.pos_of_one_le Prf.hyp0))).eqTrans
    (level_succ (pred j))

/-- Every positive exponent returning four to one is at least `3^j`. -/
theorem four_power_lower (j i : PTm n) (iPos : Γ ⊢[PRAAx] le one i)
    (eq : Γ ⊢[PRAAx] rem (pw four i) (level j) ≐ rem one (level j)) :
    Γ ⊢[PRAAx] le (pw three j) i :=
  exponent_lower (level_pos j) (four_coprime j) (four_order j) iPos eq

end LeanProofs.IPRA.AnalyticNumberTheory.TriadicGenerator

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendTriadicGenerator
export LeanProofs.IPRA.AnalyticNumberTheory.TriadicGenerator
  (level level_power repeated_cube_residue four_coprime four_order four_power_lower subst_level)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendTriadicGenerator
