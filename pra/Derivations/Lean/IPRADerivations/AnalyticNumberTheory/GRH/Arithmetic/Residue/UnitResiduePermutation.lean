import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum
import IPRADerivations.Core.BinderTactics

/-!
# Gaussian rational sums reindexed by multiplication by a unit

The multiplier and modulus are arbitrary projections from the common sum
data. The inverse is the explicit Bézout representative from `PowerResidue`.
Both compositions are the identity on indices strictly below the modulus.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.UnitResiduePermutation

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (boundedRange inverseLaw mappedBody permutation_sum)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mulBody (d q : PTm 1) : PTm 2 :=
  rem (inst1 d (var 1) * var 0) (inst1 q (var 1))

def inverseBody (d q : PTm 1) : PTm 2 :=
  PowerResidue.res (inst1 d (var 1)) (inst1 q (var 1)) (var 0)

@[simp] theorem mul_body_at (d q : PTm 1) (i x : PTm n) :
    inst2 (mulBody d q) i x = rem (inst1 d x * i) (inst1 q x) := by
  simp only [mulBody, inst2, rem, subst_ap2, PTm.subst_mul, subst_inst1, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

@[simp] theorem inverse_body_at (d q : PTm 1) (i x : PTm n) :
    inst2 (inverseBody d q) i x = PowerResidue.res (inst1 d x) (inst1 q x) i := by
  simp only [inverseBody, inst2, PowerResidue.res, PowerResidue.inv, PowerResidue.bC,
    PowerResidue.bS, PowerResidue.bT, rem, subst_ap2, PTm.subst_add, PTm.subst_mul,
    PTm.subst_monus, PTm.subst_pred, subst_eqb, gcd, subst_ex2, Bezout.subst_cur,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_inst1, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem mul_range (d q : PTm 1) (x : PTm n) (hq : Γ ⊢[PRAAx] le two (inst1 q x)) :
    Γ ⊢[PRAAx] boundedRange (mulBody d q) (inst1 q x) x := by
  ipra_enter [_hi] with [hq] using [boundedRange, mul_body_at, subst_inst1]
  exact Euler.rem_lt hq (inst1 d _ * var 0)

theorem inverse_range (d q : PTm 1) (x : PTm n) (hq : Γ ⊢[PRAAx] le two (inst1 q x)) :
    Γ ⊢[PRAAx] boundedRange (inverseBody d q) (inst1 q x) x := by
  ipra_enter [_hi] with [hq] using [boundedRange, inverse_body_at, subst_inst1]
  exact PowerResidue.res_lt hq

theorem inverse_after_mul (d q : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 q x))
    (hd : Γ ⊢[PRAAx] gcd (inst1 d x) (inst1 q x) ≐ one) :
    Γ ⊢[PRAAx] inverseLaw (mulBody d q) (inverseBody d q) (inst1 q x) x := by
  ipra_enter [hi] with [hq] using [inverseLaw, inverse_body_at, mul_body_at, subst_inst1]
  exact (PowerResidue.res_unique hq
    (by simpa only [Syn.shift, subst_inst1] using (Gcd.shift_coprime hd).wk) hi
    (Division.rem_idempotent (Euler.N_pos hq)).eqSymm).eqSymm

theorem mul_after_inverse (d q : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 q x))
    (hd : Γ ⊢[PRAAx] gcd (inst1 d x) (inst1 q x) ≐ one) :
    Γ ⊢[PRAAx] inverseLaw (inverseBody d q) (mulBody d q) (inst1 q x) x := by
  ipra_enter [hi] with [hq] using [inverseLaw, mul_body_at, inverse_body_at, subst_inst1]
  exact (PowerResidue.res_spec hq
    (by simpa only [Syn.shift, subst_inst1] using (Gcd.shift_coprime hd).wk)).eqTrans
    (Euler.rem_small hq hi)

theorem sum_permutation (t : PTm 2) (d q : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 q x))
    (hd : Γ ⊢[PRAAx] gcd (inst1 d x) (inst1 q x) ≐ one) :
    Γ ⊢[PRAAx] sum (mappedBody t (mulBody d q)) (inst1 q x) x ≐ sum t (inst1 q x) x :=
  permutation_sum t (mulBody d q) (inverseBody d q) (inst1 q x) x
    (mul_range d q x hq) (inverse_range d q x hq)
    (inverse_after_mul d q x hq hd) (mul_after_inverse d q x hq hd)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.UnitResiduePermutation
