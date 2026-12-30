import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianDiagonalSigns
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteUpperProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalRelativeTwoTerm
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalProductApproximation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalRowBudgetSum

/-! # Changing the coefficients at a fixed binary word

A character has modulus at most one. A list of coefficient errors
therefore gives the same error budget at every word. The bound does
not involve the number of words. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianBinaryAverage

open_ipra

open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteUpperProduct (uniform_product_bound factorsBounded)
open GaussianRationalFubini (rowBody row_entry)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded qnormSq distanceBounded subst_distanceBounded)
open GaussianRationalPowerAlgebra (norm_one unit_power unit_bounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRelativeTwoTerm (norm_negative)
open GaussianRationalRoundedPower (distance_mul_right_one)
open GaussianRationalRowBudgetSum (rowBounds total_error)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalTupleExpansion (choiceBody choiceData subst_choiceData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem phase_unit (k : PTm n) :
    Γ ⊢[PRAAx] qnormSq (phase k) ≐ fraction one one :=
  unit_power _ _ ((norm_negative _).eqTrans norm_one)

theorem character_bound (B : PTm 3) (M w j x : PTm n) :
    Γ ⊢[PRAAx] bounded (character (phase B) M w j x) one one := by
  refine bound_congr (.eqRefl _) (pw_base_one M) (pw_base_one M)
    (uniform_product_bound (choiceBody (factor (phase B))) M
      (choiceData two w (pairT j x)) _ _ (le_refl _) ?_)
  unfold factorsBounded
  ipra_enter [_hi] using [subst_choiceData,subst_pairT]
  ipra_scope i sh Δ shifting [w,j,x]
  have e := character_factor (Γ := Δ) (phase B) w' i j' x'
  rw [phase_at] at e
  have cap := bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (unit_bounded _ (unit_power _ _ (phase_unit _)))
  simpa only [GaussianRationalTupleExpansion.choice_entry] using! cap

theorem character_error (B : PTm 3) (c d : PTm 2) (M w j x A D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (inst2 c j x) (inst2 d j x) A D) :
    let term := fun t => inst2 (rowBody (table (phase B) t)) j (pairT w (pairT M x))
    Γ ⊢[PRAAx] distanceBounded (term c) (term d) A D := by
  intro term
  have read (t : PTm 2) := (row_entry (Γ := Γ) (table (phase B) t) w j (pairT M x)).eqTrans
    (table_at (phase B) t M w j x)
  exact distance_congr (read c).eqSymm (read d).eqSymm (one_mul _) (.eqRefl _)
    (distance_mul_right_one hd (character_bound B M w j x) h)

theorem value_error (B : PTm 3) (c d a : PTm 2) (M N x w y E D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] rowBounds c d a N x x y E D) :
    Γ ⊢[PRAAx] distanceBounded (value (phase B) c M N x w) (value (phase B) d M N x w)
      (ap2 (sumF a) N y*E) D := by
  have rows := total_error (Γ := Γ) (rowBody (table (phase B) c)) (rowBody (table (phase B) d))
    a N (pairT w (pairT M x)) (pairT w (pairT M x)) y E D hd
  refine distance_congr (.eqRefl _) (.eqRefl _) (add_zero _) (.eqRefl _)
    (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hd (rows ?_) (distance_refl_zero qone _ hd))
  unfold rowBounds
  ipra_enter [hj] with [hd] using [subst_pairT,subst_distanceBounded,subst_inst2]
  ipra_scope j sh Δ shifting [M,w,x]
  simpa only [GaussianRationalFubini.row_body_at] using! character_error B c d M' w' j x' _ _ hd (h.allOpen.wk.impE hj)

#print axioms phase_unit
#print axioms character_bound
#print axioms character_error
#print axioms value_error

end LeanProofs.IPRA.Analysis.GaussianBinaryAverage
