import IPRADerivations.Combinatorics.NewtonBernoulliPrimitive

/-! # The Newton coefficients at zero in degrees two, four and six

Only the remainders after the linear terms are needed. Check their
first differences in the ring of terms modulo provable equality. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Algebra.IntegerLinearTerm (expansion)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem mk_power (Γ : List (Fm PTm n)) (x : PTm n) (k : ℕ) :
    Q.mk Γ (pw x (num k)) = Q.mk Γ x ^ k := by
  induction k with
  | zero => exact (Q.sound (pw_zero x)).trans (_root_.pow_zero _).symm
  | succ k ih =>
    rw [_root_.pow_succ,← ih]
    exact Q.sound (pw_succ x (num k))

theorem mk_factorial (Γ : List (Fm PTm n)) (k : ℕ) :
    Q.mk Γ (fact (num k)) = (k.factorial : Q Γ) := by
  induction k with
  | zero =>
    rw [Nat.factorial_zero,Nat.cast_one]
    exact Q.sound (fact_zero zero)
  | succ k ih =>
    have e : Q.mk Γ (fact (num (k+1))) = Q.mk Γ (fact (num k)) * Q.mk Γ (num (k+1)) :=
      Q.sound (fact_succ (num k) zero)
    rw [e,ih,Q.mk_num,Nat.factorial_succ,Nat.mul_comm (k+1),Nat.cast_mul]

private def r₂ : ZT 1 :=
  ZT.natLit 2 * ZT.ofNat (var 0) - ZT.natLit 3

private def r₄ : ZT 1 :=
  let x := ZT.ofNat (var 0 : PTm 1)
  ZT.natLit 4 * x * (x * (ZT.natLit 6 * x - ZT.natLit 15) + ZT.natLit 10)

private def r₆ : ZT 1 :=
  let x := ZT.ofNat (var 0 : PTm 1)
  ZT.natLit 120 * x * (x*x * (x * (ZT.natLit 6 * x - ZT.natLit 21) + ZT.natLit 21) -
    ZT.natLit 7)

private theorem squares : IsPrimitive 2 1 0 r₂ := by
  intro n Γ m
  simp only [primitive,r₂,ZT.subst_mul,ZT.subst_sub,ZT.subst_natLit,
    ZT.subst_ofNat,Syn.subst_var,Matrix.cons_val_zero]
  ipra_lc [expansion,mk_factorial,mk_power,map_pow,show Nat.factorial (2+1) = 6 from rfl]

private theorem fourths : IsPrimitive 4 0 4 r₄ := by
  intro n Γ m
  simp only [primitive,r₄,ZT.subst_mul,ZT.subst_sub,ZT.subst_add,ZT.subst_natLit,
    ZT.subst_ofNat,Syn.subst_var,Matrix.cons_val_zero]
  ipra_lc [expansion,mk_factorial,mk_power,map_pow,show Nat.factorial (4+1) = 120 from rfl]

private theorem sixths : IsPrimitive 6 120 0 r₆ := by
  intro n Γ m
  simp only [primitive,r₆,ZT.subst_mul,ZT.subst_sub,ZT.subst_add,ZT.subst_natLit,
    ZT.subst_ofNat,Syn.subst_var,Matrix.cons_val_zero]
  ipra_lc [expansion,mk_factorial,mk_power,map_pow,show Nat.factorial (6+1) = 5040 from rfl]

theorem beta_two (N : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (beta N two zero) (ZT.ofNat (pw N two)) := by
  change Γ ⊢[PRAAx] ZT.eq (beta N (num 2) zero) (ZT.ofNat (pw N (num 2)))
  ipra_zlc beta_of_primitive (Γ := Γ) N squares

theorem beta_four (N : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (beta N (num 4) zero) (-ZT.ofNat (num 4 * pw N (num 4))) := by
  ipra_zlc beta_of_primitive (Γ := Γ) N fourths

theorem beta_six (N : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (beta N (num 6) zero) (ZT.ofNat (num 120 * pw N (num 6))) := by
  ipra_zlc beta_of_primitive (Γ := Γ) N sixths

#print axioms beta_two
#print axioms beta_four
#print axioms beta_six

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
