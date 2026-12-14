import IPRADerivations.Algebra.FiniteSeries.BinomialConvolution
import IPRADerivations.Algebra.FiniteSeries.ScaleProduct
import IPRADerivations.Combinatorics.BinomialIdentities

/-! # Convert ordinary products to products of factorial-scaled coefficients

Scale each coefficient of order i by i! before taking the binomial
convolution. No factorial needs to be invertible in the coefficient system.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem factorial_pair (q F R S A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] coeffScale q F (fact m) (coeffMul q F R S A B) ≐
      coeffScale q F (binom m i) (coeffMul q F R S
        (coeffScale q F (fact i) A) (coeffScale q F (fact (monus m i)) B)) := by
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (coeff_scale_product _ _ _ _ _ _ _ _ hq hF)).eqSymm
  refine Prf.eqTrans ?_ (scale_mul _ _ _ _ _ hq).eqSymm
  have eq := (binom_eq hi).eqTrans (mul_comm _ _)
  ipra_rw [eq] using [subst_coeffScale]

private def factorialPrefix (g g' : PTm 2) (q F B B' m : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m) ⟶
    coeffScale (Syn.shift q) (Syn.shift F) (fact (var 0)) (inst2 g (var 0) (Syn.shift B)) ≐
      inst2 g' (var 0) (Syn.shift B'))
omit [Coefficients] in
ipra_subst factorialPrefix [subst_coeffScale,subst_inst2,fact,Syn.subst_shift,Syn.shift_subst]

private theorem factorial_prefix_at {g g' : PTm 2} {q F B B' m i : PTm n}
    (h : Γ ⊢[PRAAx] factorialPrefix g g' q F B B' m) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] coeffScale q F (fact i) (inst2 g i B) ≐ inst2 g' i B' := by
  ipra_elim h at i with [hi] using [factorialPrefix,subst_coeffScale,subst_inst2,fact]

theorem factorial_convolution (f g f' g' : PTm 2) (q F R S A B A' B' m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (fact (var 0)) (inst2 f (var 0) (Syn.shift A)) ≐
        inst2 f' (var 0) (Syn.shift A')))
    (hb : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (fact (var 0)) (inst2 g (var 0) (Syn.shift B)) ≐
        inst2 g' (var 0) (Syn.shift B'))) :
    Γ ⊢[PRAAx] coeffScale q F (fact m) (cauchy f g q F R S A B m) ≐
      binomialConvolution f' g' q F R S A' B' m := by
  change Γ ⊢[PRAAx] factorialPrefix g g' q F B B' m at hb
  refine fold_scale _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq,hF,hb] using [subst_crossData,subst_factorialPrefix,fact]
  ipra_scope i sh Δ shifting [m]
  refine (scalar_right_congr _ _ _ (cross_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqSymm
  have hle := Common.le_of_lt_succ hi
  refine (factorial_pair _ _ _ _ _ _ _ _ hq hF hle).eqTrans ?_
  exact scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (ha.allOpen.wk.impE hle)
    (factorial_prefix_at hb (Common.monus_le_self m' i)))

#print axioms factorial_pair
#print axioms factorial_convolution

end LeanProofs.IPRA.Algebra.FiniteSeries
