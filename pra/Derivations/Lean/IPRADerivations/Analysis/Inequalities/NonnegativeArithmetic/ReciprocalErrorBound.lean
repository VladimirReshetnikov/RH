import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFractionSumBound
import IPRADerivations.Core.OrderTactics

/-! # Amplifying a sum of reciprocal errors

Given an upper bound U on the reciprocal sum and a multiplier in [0,A],
errors P/(D q) contribute at most one half if 2 A P U ≤ D. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.ReciprocalError

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order subst_fraction)
open RationalAlgebra (multiply_monotone_right)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalFiniteSum (sum sum_le_fraction fraction_reciprocal_bound)
open RationalGaussianEmbedding (scalarZero)
open RationalNonnegativePowers (nat_mul_fraction)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : PTm 2) (P D : PTm 1)

def reciprocal : PTm 2 := fraction one (succ (succ g))

def loss : PTm 2 := fraction (inst1 P (var 1)) (inst1 D (var 1) * succ (succ g))

theorem reciprocal_at (i y : PTm n) :
    inst2 (reciprocal g) i y = fraction one (succ (succ (inst2 g i y))) := by
  simp only [reciprocal,inst2,subst_fraction,one,PTm.subst_zero,PTm.subst_succ]

theorem loss_at (i y : PTm n) :
    inst2 (loss g P D) i y = fraction (inst1 P y) (inst1 D y * succ (succ (inst2 g i y))) := by
  simp only [loss,inst2,subst_fraction,PTm.subst_mul,PTm.subst_succ,subst_inst1,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

theorem sum_bound {J y U : PTm n} (hd : Γ ⊢[PRAAx] le one (inst1 D y))
    (h : Γ ⊢[PRAAx] rationalLE (sum (reciprocal g) J y) (fraction U one)) :
    Γ ⊢[PRAAx] rationalLE (sum (loss g P D) J y) (fraction (inst1 P y * U) (inst1 D y)) := by
  refine sum_le_fraction _ _ _ _ _ _ _ _ hd ?_ h
  ipra_enter [_hi] with [hd] using [subst_inst1,subst_le]
  rw [loss_at,reciprocal_at]
  exact fraction_reciprocal_bound _ hd (Common.one_le_succ _)

theorem half {a b A B Q : PTm n} (hq : Γ ⊢[PRAAx] le one Q)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a ⋏ rationalLE a (fraction A one))
    (hb : Γ ⊢[PRAAx] rationalLE b (fraction B Q)) (paid : Γ ⊢[PRAAx] le (two*A*B) Q) :
    Γ ⊢[PRAAx] rationalLE (multiply a b) (fraction one two) := by
  have pos := fraction_order zero one B Q (le_refl _) hq (by ipra_le!)
  refine transitive (multiply_monotone a _ _ (nonneg_num_of_rationalLE_zero ha.andE₁) hb) ?_
  refine transitive (multiply_monotone_right _ _ _ (nonneg_num_of_rationalLE_zero pos) ha.andE₂) ?_
  refine rationalLE_congr (nat_mul_fraction hq (.eqRefl (A*B))).eqSymm (.eqRefl _)
    (fraction_order _ _ one two hq Common.one_le_two ?_)
  ipra_le sl paid

#print axioms sum_bound
#print axioms half

end LeanProofs.IPRA.Analysis.ReciprocalError
