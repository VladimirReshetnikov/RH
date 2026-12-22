import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerOrder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! # Orders modulo powers of two

Repeated squaring of `1 + 2^(k+2) u` with odd `u` raises the exponent
of two in the difference from one by exactly one at each step. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DyadicGenerator

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right)
open PrimePowerOrder
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The modulus `2^(k+2+j)`. -/
def level (k j : PTm n) : PTm n := (two*two)*pw two (k+j)

ipra_subst level [PTm.subst_mul,PTm.subst_add,subst_ap2,PTm.subst_num]

/-- The candidate `1 + 2^(k+2) u` at the initial level. -/
def generator (k u : PTm n) : PTm n := one+level k zero*u

ipra_subst generator [PTm.subst_mul,PTm.subst_add,PTm.subst_num,PTm.subst_zero]

theorem rem_two_of_not_dvd (x : PTm n) (h : Γ ⊢[PRAAx] neg (dvd two x)) :
    Γ ⊢[PRAAx] rem x two ≐ one := by
  have sm := (div_mod (Γ := Γ) x one).andE₂
  refine .orE (zero_or_succ (rem x two)) (.botE _ (.impE h.wk Prf.hyp0)) ?_
  exact le_antisymm (Order.le_of_lt_succ sm.wk) (Common.one_le_of_pos Prf.hyp0)

theorem level_multiply (k s : PTm n) :
    Γ ⊢[PRAAx] level k s ≐ level k zero*pw two s := by
  unfold level
  have hp : Γ ⊢[PRAAx] pw two (k+s) ≐ pw two (k+zero)*pw two s :=
    (pw_add two k s).eqTrans (congrMul (congrPw (.eqRefl two) (add_zero k).eqSymm) (.eqRefl _))
  ipra_lc 𝔞 ((two : PTm n)*two) * natEq hp

theorem level_succ (k j : PTm n) : Γ ⊢[PRAAx] level k (succ j) ≐ two*level k j := by
  unfold level
  have h := (congrPw (.eqRefl (two : PTm n)) (add_succ (Γ := Γ) k j)).eqTrans (pw_succ two (k+j))
  ipra_lc 𝔞 ((two : PTm n)*two) * natEq h

private theorem one_lt_level (k j : PTm n) : Γ ⊢[PRAAx] lt one (level k j) := by
  dsimp only [level]
  ipra_le! with [pw_one_le (Γ := Γ) Common.one_le_two (k+j)]

private theorem repeat_base (k u : PTm n) (odd : Γ ⊢[PRAAx] rem u two ≐ one) :
    Γ ⊢[PRAAx] rem (pw (generator k u) (pw two zero)) (two*level k zero) ≐ one+level k zero := by
  apply residue_of_witness (quo u two) (le_refl two) (one_lt_level k zero)
  unfold generator
  ipra_rw [pw_zero two, Common.pw_one]
  exact congrAdd (.eqRefl _) (congrMul (.eqRefl _)
    ((div_mod_eq u two).eqTrans ((congrAdd (.eqRefl _) odd).eqTrans (add_comm _ _))))

private theorem repeat_step (k u j : PTm n)
    (prev : Γ ⊢[PRAAx] rem (pw (generator k u) (pw two j)) (two*level k j) ≐ one+level k j) :
    Γ ⊢[PRAAx] rem (pw (generator k u) (pw two (succ j))) (two*level k (succ j)) ≐ one+level k (succ j) := by
  let g := generator k u
  let x := pw g (pw two j)
  let q := quo x (two*level k j)
  let C := one+two*q
  let D := pw two (k+j)
  let Q := q+D*C*C
  apply residue_of_witness Q (le_refl two) (one_lt_level k (succ j))
  ipra_rw [pw_succ two j, ← pw_pow g (pw two j) two, Common.pw_two x, witness_of_residue prev, level_succ k j]
  dsimp only [q, Q, C, D, level]
  ipra_ring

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

/-- The power `2^j` gives residue one modulo `2^(k+2+j)`. -/
theorem power_at_level (k u j : PTm n) (odd : Γ ⊢[PRAAx] rem u two ≐ one) :
    Γ ⊢[PRAAx] rem (pw (generator k u) (pw two j)) (level k j) ≐ rem one (level k j) :=
  rem_one_of_residue (repeated_square_residue k u j odd)

/-- The previous exponent leaves a nontrivial residue at the next
level. -/
theorem preceding_power_nontrivial (k u j : PTm n) (odd : Γ ⊢[PRAAx] rem u two ≐ one) :
    Γ ⊢[PRAAx] neg (rem (pw (generator k u) (pw two j)) (level k (succ j)) ≐
      rem one (level k (succ j))) :=
  nontrivial_of_residue (one_lt_level k (succ j)) (le_of_lt (one_lt_level k j))
    (level_succ k j) (repeated_square_residue k u j odd)

theorem level_power (k j : PTm n) :
    Γ ⊢[PRAAx] level k j ≐ pw two (succ (succ (k+j))) := by
  dsimp only [level]
  ipra_rw [pw_succ two (succ (k+j)), pw_succ two (k+j)]
  ipra_ring

/-- The generator is a unit at every dyadic level, for any `u`. -/
theorem generator_coprime (k u j : PTm n) :
    Γ ⊢[PRAAx] gcd (generator k u) (level k j) ≐ one := by
  have eq : Γ ⊢[PRAAx] generator k u ≐ one+two*((two*pw two (k+zero))*u) := by
    unfold generator level
    ipra_ring
  exact (Gcd.congrGcd (.eqRefl _) (level_power k j)).eqTrans
    (coprime_pow_right (Gcd.coprime_of_one_add_mul eq) _)

/-- For odd `u` the order of `1 + 2^(k+2) u` modulo `2^(k+2+j)` is `2^j`. -/
theorem order_at_level (k u j : PTm n) (odd : Γ ⊢[PRAAx] rem u two ≐ one) :
    Γ ⊢[PRAAx] ord (generator k u) (level k j) ≐ pw two j := by
  refine exact_order_of_residues prime_two (one_lt_level k j) (le_of_lt (one_lt_level k (pred j)))
    (generator_coprime k u j) (repeated_square_residue k u j odd)
    (repeated_square_residue k u (pred j) odd) (.impI ?_)
  exact (congrMul (.eqRefl (two*two))
    (congrPw (.eqRefl two) (congrAdd (.eqRefl k) (Common.pos_of_one_le Prf.hyp0)))).eqTrans
      (level_succ k (pred j))

end LeanProofs.IPRA.AnalyticNumberTheory.DyadicGenerator

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendDyadicGenerator
export LeanProofs.IPRA.AnalyticNumberTheory.DyadicGenerator
  (level generator level_succ repeated_square_residue power_at_level preceding_power_nontrivial
   level_power generator_coprime order_at_level subst_level subst_generator)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendDyadicGenerator
