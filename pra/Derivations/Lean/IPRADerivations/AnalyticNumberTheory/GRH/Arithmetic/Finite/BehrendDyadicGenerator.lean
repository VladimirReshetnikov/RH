import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendPrimePowerOrder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtBijection
import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RSA
import IPRADerivations.Foundations.ChineseRemainder

/-! Exact growth of the original dyadic place generator by repeated
squaring. Its residual cofactor stays odd at each level. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendDyadicGenerator

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.RSA (pw_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open BehrendPrimePowerOrder (exact_order)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The modulus with exponent (k+2+j). -/
def level (k j : PTm n) : PTm n := (two*two)*pw two (k+j)

ipra_subst level [PTm.subst_mul,PTm.subst_add,subst_ap2,PTm.subst_num]

/-- A unit candidate with odd cofactor (u) at the initial level. -/
def generator (k u : PTm n) : PTm n := one+level k zero*u

ipra_subst generator [PTm.subst_mul,PTm.subst_add,PTm.subst_num,PTm.subst_zero]

theorem level_succ (k j : PTm n) : Γ ⊢[PRAAx] level k (succ j) ≐ two*level k j := by
  unfold level
  have h := (congrPw (.eqRefl (two : PTm n)) (add_succ (Γ := Γ) k j)).eqTrans (pw_succ two (k+j))
  ipra_lc 𝔞 ((two : PTm n)*two) * natEq h

private theorem one_lt_level (k j : PTm n) : Γ ⊢[PRAAx] lt one (level k j) := by
  have initial : Γ ⊢[PRAAx] le two ((two : PTm n)*two) :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (Common.mul_le_mul (le_refl two) Common.one_le_two)
  exact le_trans initial (le_congr (Common.mul_one_right (two*two)) (.eqRefl _)
    (Common.mul_le_mul (le_refl (two*two)) (pw_one_le Common.one_le_two (k+j))))

private theorem residue_of_witness (k j x u : PTm n)
    (witness : Γ ⊢[PRAAx] x ≐ one+level k j*(one+two*u)) :
    Γ ⊢[PRAAx] rem x (two*level k j) ≐ one+level k j := by
  let P := level k j
  have lowP := one_lt_level (Γ := Γ) k j
  have low : Γ ⊢[PRAAx] lt (one+P) (two*P) := by
    have upper : Γ ⊢[PRAAx] P+P ≐ two*P := by ipra_ring
    have lower : Γ ⊢[PRAAx] succ (one+P) ≐ (two : PTm n)+P := by ipra_ring
    exact le_congr lower.eqSymm upper (add_le_add₂ lowP (le_refl P))
  have pos : Γ ⊢[PRAAx] two*P ≐ succ (pred (two*P)) :=
    Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two (le_of_lt lowP))
  have eq : Γ ⊢[PRAAx] x ≐ (two*P)*u+(one+P) := by
    ipra_lc natEq witness
  exact (div_mod_unique_at pos eq low).andE₂

private theorem witness_of_residue (k j x : PTm n)
    (residue : Γ ⊢[PRAAx] rem x (two*level k j) ≐ one+level k j) :
    Γ ⊢[PRAAx] x ≐ one+level k j*(one+two*quo x (two*level k j)) := by
  let P := level k j
  have hP : Γ ⊢[PRAAx] le one P :=
    le_trans Common.one_le_two (one_lt_level k j)
  have pos : Γ ⊢[PRAAx] two*P ≐ succ (pred (two*P)) :=
    Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two hP)
  have read := (LeanProofs.IPRA.div_mod_at (x := x) pos).andE₁
  ipra_lc natEq read + natEq residue

private theorem pw_two (x : PTm n) : Γ ⊢[PRAAx] pw x two ≐ x*x :=
  (pw_succ x one).eqTrans (congrMul (Common.pw_one x) (.eqRefl x))

private theorem repeat_base (k u : PTm n) (odd : Γ ⊢[PRAAx] rem u two ≐ one) :
    Γ ⊢[PRAAx] rem (pw (generator k u) (pw two zero)) (two*level k zero) ≐ one+level k zero := by
  have e := (div_mod u one).andE₁.eqTrans (congrAdd (.eqRefl _) odd)
  have first : Γ ⊢[PRAAx] pw (generator k u) (pw two zero) ≐ generator k u :=
    (congrPw (.eqRefl (generator k u)) (pw_zero two)).eqTrans (Common.pw_one _)
  apply residue_of_witness k zero _ (quo u two)
  exact first.eqTrans (congrAdd (.eqRefl one) (congrMul (.eqRefl _) (e.eqTrans (add_comm _ _))))

private theorem repeat_step (k u j : PTm n)
    (prev : Γ ⊢[PRAAx] rem (pw (generator k u) (pw two j)) (two*level k j) ≐ one+level k j) :
    Γ ⊢[PRAAx] rem (pw (generator k u) (pw two (succ j))) (two*level k (succ j)) ≐ one+level k (succ j) := by
  let g := generator k u
  let x := pw g (pw two j)
  let q := quo x (two*level k j)
  let C := one+two*q
  let D := pw two (k+j)
  have read : Γ ⊢[PRAAx] x ≐ one+level k j*C := witness_of_residue k j x prev
  have next : Γ ⊢[PRAAx] pw g (pw two (succ j)) ≐ x*x :=
    (congrPw (.eqRefl g) (pw_succ two j)).eqTrans
      ((pw_mul g (pw two j) two).eqSymm.eqTrans (pw_two x))
  let Q := q+D*C*C
  have expansion : Γ ⊢[PRAAx] (one+level k j*C)*(one+level k j*C) ≐ one+(two*level k j)*(one+two*Q) := by
    dsimp only [Q,C,D,level]
    ipra_ring
  exact residue_of_witness k (succ j) _ Q (next.eqTrans
    ((congrMul read read).eqTrans (expansion.eqTrans
      (congrAdd (.eqRefl one) (congrMul (level_succ k j).eqSymm (.eqRefl _))))))

/-- Repeated squaring gives the exact residue at the next dyadic
level, including the final nonzero bit of the cofactor. -/
theorem repeated_square_residue (k u j : PTm n) (odd : Γ ⊢[PRAAx] rem u two ≐ one) :
    Γ ⊢[PRAAx] rem (pw (generator k u) (pw two j)) (two*level k j) ≐ one+level k j := by
  let P : Fm PTm (n+1) :=
    rem (pw (generator (Syn.shift k) (Syn.shift u)) (pw two (var 0)))
      (two*level (Syn.shift k) (var 0)) ≐ one+level (Syn.shift k) (var 0)
  ipra_qfind_at j with P [P,subst_generator,subst_level,subst_ap2,
    PTm.subst_add,PTm.subst_mul,PTm.subst_num,PTm.subst_succ]
  · exact repeat_base k u odd
  · exact repeat_step (Syn.shift k) (Syn.shift u) (var 0) Prf.hyp0

/-- At level (k+2+j) the generator to exponent (2^j) is a
unit residue equal to one. -/
theorem power_at_level (k u j : PTm n) (odd : Γ ⊢[PRAAx] rem u two ≐ one) :
    Γ ⊢[PRAAx] rem (pw (generator k u) (pw two j)) (level k j) ≐ rem one (level k j) := by
  let x := pw (generator k u) (pw two j)
  let P := level k j
  let C := one+two*quo x (two*P)
  have eq := witness_of_residue k j x (repeated_square_residue k u j odd)
  have pos : Γ ⊢[PRAAx] P ≐ succ (pred P) :=
    Common.pos_of_one_le (le_of_lt (one_lt_level k j))
  exact (congrAp2 remF eq (.eqRefl P)).eqTrans
    (LeanProofs.IPRA.Division.div_mod_add_mul (x := one) (k := C) pos).andE₂

/-- The previous exponent leaves a nontrivial residue at the next
level. -/
theorem preceding_power_nontrivial (k u j : PTm n) (odd : Γ ⊢[PRAAx] rem u two ≐ one) :
    Γ ⊢[PRAAx] neg (rem (pw (generator k u) (pw two j)) (level k (succ j)) ≐
      rem one (level k (succ j))) := by
  let M := level k (succ j)
  have small := one_lt_level (Γ := Γ) k (succ j)
  have pos : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le (le_of_lt small)
  have proper := (congrAp2 remF (.eqRefl _) (level_succ k j)).eqTrans
    (repeated_square_residue k u j odd)
  have exactOne := rem_small pos small
  refine .impI ?_
  let Δ := (rem (pw (generator k u) (pw two j)) M ≐ rem one M) :: Γ
  have contradiction : Δ ⊢[PRAAx] one+level k j ≐ one :=
    proper.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans exactOne.wk)
  have zeroLevel : Δ ⊢[PRAAx] level k j ≐ zero := by
    ipra_lc natEq contradiction
  have posLevel : Γ ⊢[PRAAx] level k j ≐ succ (pred (level k j)) :=
    Common.pos_of_one_le (le_of_lt (one_lt_level k j))
  exact succ_ne_zero (posLevel.wk.eqSymm.eqTrans zeroLevel)


theorem level_power (k j : PTm n) :
    Γ ⊢[PRAAx] level k j ≐ pw two (succ (succ (k+j))) := by
  unfold level
  refine ((pw_succ two (succ (k+j))).eqTrans
    ((congrMul (pw_succ two (k+j)) (.eqRefl two)).eqTrans ?_)).eqSymm
  ipra_ring

/-- The generator is a unit at every level of the original dyadic
tower. -/
theorem generator_coprime (k u j : PTm n) :
    Γ ⊢[PRAAx] gcd (generator k u) (level k j) ≐ one := by
  let G := generator k u
  let D := (two*pw two (k+zero))*u
  have evenForm : Γ ⊢[PRAAx] G ≐ one+two*D := by
    dsimp only [G,generator,level,D]
    ipra_ring
  have gPos : Γ ⊢[PRAAx] G ≐ succ (pred G) :=
    Common.pos_of_one_le (le_add_right one _)
  have twoPos : Γ ⊢[PRAAx] (two : PTm n) ≐ succ (pred two) := Common.succ_pos one
  have remG : Γ ⊢[PRAAx] rem G two ≐ one :=
    (congrAp2 remF evenForm (.eqRefl _)).eqTrans
      ((LeanProofs.IPRA.Division.div_mod_add_mul (x := one) (k := D) twoPos).andE₂.eqTrans
        (rem_small twoPos (le_refl two)))
  have notEven : Γ ⊢[PRAAx] neg (dvd two G) :=
    .impI (succ_ne_zero (remG.wk.eqSymm.eqTrans Prf.hyp0))
  have powCop := coprime_pow gPos (gcd_comm_one gPos (gcd_prime prime_two notEven)) (succ (succ (k+j)))
  have modulus := level_power (Γ := Γ) k j
  have read : Γ ⊢[PRAAx] gcd G (level k j) ≐ gcd G (pw two (succ (succ (k+j)))) := by
    simpa only [inst2,gcd,subst_ex2,PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
      using congrInst2 (gcd (var 0) (var 1) : PTm 2) (.eqRefl G) modulus
  exact read.eqTrans powCop

/-- The original generator 1+2^(k+2)u for odd u has exact order
2^j modulo 2^(k+2+j). -/
theorem order_at_level (k u j : PTm n) (odd : Γ ⊢[PRAAx] rem u two ≐ one) :
    Γ ⊢[PRAAx] ord (generator k u) (level k j) ≐ pw two j := by
  let G := generator k u
  let M := level k j
  have pM : Γ ⊢[PRAAx] M ≐ succ (pred M) :=
    Common.pos_of_one_le (le_of_lt (one_lt_level k j))
  apply exact_order two G M j prime_two pM (generator_coprime k u j) (power_at_level k u j odd)
  refine .impI (.impI ?_)
  let t := pred j
  have jPos : le one j :: Γ ⊢[PRAAx] j ≐ succ t := Common.pos_of_one_le Prf.hyp0
  have modEq : le one j :: Γ ⊢[PRAAx] M ≐ level k (succ t) :=
    congrMul (.eqRefl (two*two)) (congrPw (.eqRefl two) (congrAdd (.eqRefl k) jPos))
  exact .impE (preceding_power_nontrivial k u t odd).wk.wk
    ((congrAp2 remF (.eqRefl _) modEq.wk.eqSymm).eqTrans
      (Prf.hyp0.eqTrans (congrAp2 remF (.eqRefl one) modEq.wk)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendDyadicGenerator
