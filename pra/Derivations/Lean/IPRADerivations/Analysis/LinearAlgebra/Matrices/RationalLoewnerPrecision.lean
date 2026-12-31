import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalErrorRemoval
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # Removing a rational error in a matrix comparison

The required precision may depend on the vector being tested. This
allows auxiliary matrices to change with precision while the two
matrices in the conclusion remain fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalLoewnerPrecision

open_ipra
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalAlgebra (multiply_commutative multiply_add add_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalDivision (rationalEq_symm)
open RationalErrorRemoval (precision exact_at_precision)
open RationalLocalInversion (scaleMat)
open RationalMatrixScaling (subst_scaleMat)
open RationalOrderLaws (rationalLE_of_rationalEq_right)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe loewnerLe_at quadForm_scaleMat)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A H m R C Q : PTm n}

def comparisons (A H m R C : PTm n) :=
  Fm.all (le one (var 0) ⟶ loewnerLe (Syn.shift A)
    (scaleMat (add (Syn.shift R) (fraction (Syn.shift C) (var 0)))
      (Syn.shift H) (Syn.shift m) (Syn.shift m)) (Syn.shift m))

ipra_subst comparisons [Syn.shift_subst,Syn.subst_shift,subst_loewnerLe,subst_scaleMat,
  subst_add,subst_fraction]

theorem at_precision (h : Γ ⊢[PRAAx] comparisons A H m R C) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] loewnerLe A (scaleMat (add R (fraction C Q)) H m m) m := by
  ipra_elim h at Q with [hq] using [comparisons,subst_loewnerLe,subst_scaleMat,subst_add,subst_fraction]

theorem at_vector (v : PTm n) (h : Γ ⊢[PRAAx] comparisons A H m R C) :
    Γ ⊢[PRAAx] rationalLE (quadForm A v m) (quadForm (scaleMat R H m m) v m) := by
  let a := quadForm A v m
  let w := quadForm H v m
  let q := precision a (multiply R w) w C
  have hq : Γ ⊢[PRAAx] le one q := Common.one_le_succ _
  have raw := loewnerLe_at (v := v) (at_precision h hq)
  have cap := rationalLE_of_rationalEq_right (quadForm_scaleMat _ _ _ _) raw
  refine rationalLE_of_rationalEq_right (rationalEq_symm (quadForm_scaleMat _ _ _ _))
    (exact_at_precision a (multiply R w) w C ?_)
  refine rationalLE_congr (.eqRefl _) ?_ cap
  exact (multiply_commutative _ _).eqTrans ((multiply_add _ _ _).eqTrans
    (add_congr (multiply_commutative _ _) (multiply_commutative _ _)))

theorem exact_order (h : Γ ⊢[PRAAx] comparisons A H m R C) :
    Γ ⊢[PRAAx] loewnerLe A (scaleMat R H m m) m := by
  unfold loewnerLe
  ipra_enter with [h] using [subst_comparisons,subst_scaleMat,subst_rationalLE,subst_quadForm]
  exact at_vector _ h

#print axioms subst_comparisons
#print axioms at_precision
#print axioms at_vector
#print axioms exact_order

end LeanProofs.IPRA.Analysis.RationalLoewnerPrecision
