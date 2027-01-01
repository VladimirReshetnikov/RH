import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianWeightedRow
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixColumn
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity

/-! Transfer a bound on a Gaussian column to a nearby column.
All row errors have the same rational radius. The row count is
charged only on those errors. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFubini (row)
open GaussianRationalHorner (qadd qzero qadd_represents)
open GaussianRationalMetric (qnormSq qnormSq_canonical qsub qsub_represents distanceBounded subst_distanceBounded
  squaredTolerance)
open GaussianRationalProductWitness (qnormSq_congr)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_add natCode_multiply natCode_nonnegative
  add_monotone)
open GaussianRationalThreeTermBudget (denominator_positive first_represents second_represents)
open RationalAlgebra (positive_product multiply_commutative multiply_congr multiply_associative
  multiply_add add_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalConvexSecants (scale)
open RationalNormalForm (normalize_well_formed)
open RationalSumAdditivity (addedBody added_term sum_additive)
open RationalSumConstants (sum_constant constantBody term_constant multiply_one_right)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open TerminalRowGramDiagonal (diagonalValue normBody)
open private unit_norm_at from IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianProjectionNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

def norm (A b j : PTm n) := diagonalValue w A b zero j

def close (A B b j k c d : PTm n) := Fm.all (lt (var 0) (Syn.shift b) ⟶
  distanceBounded (cell (Syn.shift A) (var 0) (Syn.shift j)) (cell (Syn.shift B) (var 0) (Syn.shift k))
    (Syn.shift c) (Syn.shift d))

def error (b c d : PTm n) := scale b (squaredTolerance c d)

ipra_subst norm
ipra_subst close [Syn.shift_subst,Syn.subst_shift]
ipra_subst error [scale,RationalArithmetic.subst_multiply,GaussianRationalSyntheticBounds.subst_natCode]

theorem exact_close {A B b j q : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] GaussianMatrixColumn.column A j B b) :
    Γ ⊢[PRAAx] close A B b j zero one q := by
  unfold close
  ipra_enter [hl] with [h,hq] using [subst_distanceBounded,subst_cell,GaussianMatrixColumn.subst_column]
  ipra_rw [GaussianMatrixColumn.at_row h hl] using [subst_distanceBounded]
  exact MetricTactics.distance_refl hq

private theorem recover (u v : PTm n) :
    Γ ⊢[PRAAx] qnormSq (qadd v (qsub u v)) ≐ qnormSq u := by
  have h := denominator_positive (Γ := Γ) u v qzero qzero
  have a := first_represents (Γ := Γ) u v qzero qzero
  have b := second_represents (Γ := Γ) u v qzero qzero
  refine GaussianRationalRelativeTwoTerm.norm_of_representations _ _ _ _ _ h
    (qadd_represents _ _ _ _ _ h b (qsub_represents _ _ _ _ _ h a b)) a ?_
  apply GaussianRootAlgebra.normSq_equal
  apply GaussianRootAlgebra.equal_of_values
  all_goals simp only [GaussianRootAlgebra.re_add,GaussianRootAlgebra.im_add,GaussianRootAlgebra.re_sub,
    GaussianRootAlgebra.im_sub]; ring

theorem point (u v c d : PTm n)
    (h : Γ ⊢[PRAAx] distanceBounded u v c d) :
    Γ ⊢[PRAAx] rationalLE (qnormSq u) (scale two (add (qnormSq v) (squaredTolerance c d))) := by
  have oneStep : Γ ⊢[PRAAx] rationalLE (qnormSq v) (scale one (qnormSq v)) :=
    rationalLE_congr (.eqRefl _) ((multiply_commutative _ _).eqTrans
      (multiply_one_right _ (qnormSq_canonical v))).eqSymm (reflexive _)
  have left := GaussianFiniteSumSquaredNorm.squared_norm_step one v (qsub u v)
    (qnormSq v) (le_refl one) (GaussianFiniteSumSquaredNorm.squared_norm_nonnegative v) oneStep
  exact transitive (rationalLE_congr (recover u v) (.eqRefl _) left)
    (multiply_monotone (natCode two) _ _ (natCode_nonnegative two)
      (add_monotone _ _ _ _ (reflexive _) h))

theorem column (A B b j k c d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] close A B b j k c d) :
    Γ ⊢[PRAAx] rationalLE (norm A b j) (scale two (add (norm B b k) (error b c d))) := by
  let T := normBody w
  let S := addedBody T constantBody
  let D := squaredTolerance c d
  let a := pairT A (pairT zero (pairT j j))
  let z := pairT B (pairT zero (pairT k k))
  have ec := (sum_constant (Γ := Γ) b D (normalize_well_formed _ _ (positive_product hd hd))).eqTrans
    (multiply_commutative _ _)
  have e := (sum_additive (Γ := Γ) T constantBody b z D).eqTrans (add_congr (.eqRefl _) ec)
  have r := (sum_homogeneous (Γ := Γ) S b (natCode two) (pairT z D)).eqTrans
    (multiply_congr (.eqRefl _) e)
  refine rationalLE_congr (.eqRefl _) r ?_
  refine RationalFiniteSum.sum_monotone T (scaledBody S) b a (pairT (natCode two) (pairT z D)) ?_
  dsimp only [a,z,D]
  ipra_enter [hi] with [h]
  ipra_scope i sh Δ shifting [A,B,j,k,c,d]
  let z' := pairT B' (pairT zero (pairT k' k'))
  let D' := squaredTolerance c' d'
  ipra_specialize h at i as u with [hi] using [close]
  have e' := added_term (Γ := Δ) T constantBody i z' D'
  rw [term_constant] at e'
  have r' := (scaled_term (Γ := Δ) S i (natCode two) (pairT z' D')).eqTrans
    (multiply_congr (.eqRefl _) (e'.eqTrans (add_congr (unit_norm_at B' k' i) (.eqRefl _))))
  exact rationalLE_congr (unit_norm_at A' j' i).eqSymm r'.eqSymm (point _ _ _ _ u)

theorem transfer (A B b j k c d L : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] close A B b j k c d)
    (cap : Γ ⊢[PRAAx] rationalLE (norm B b k) L)
    (budget : Γ ⊢[PRAAx] rationalLE (error b c d) L)
    (hl : Γ ⊢[PRAAx] RationalNormalForm.wellFormed L) :
    Γ ⊢[PRAAx] rationalLE (norm A b j) (scale (num 4) L) := by
  have oneL := multiply_one_right (Γ := Γ) L hl
  have dbl : Γ ⊢[PRAAx] add L L ≐ scale two L :=
    (add_congr oneL.eqSymm oneL.eqSymm).eqTrans ((multiply_add L _ _).eqSymm.eqTrans
      ((multiply_congr (.eqRefl _) (natCode_add one one)).eqTrans
        ((multiply_commutative _ _).eqTrans (multiply_congr (natCode_congr (by ipra_ring)) (.eqRefl _)))))
  have e : Γ ⊢[PRAAx] scale two (add L L) ≐ scale (num 4) L :=
    (multiply_congr (.eqRefl _) dbl).eqTrans ((multiply_associative _ _ _).eqSymm.eqTrans
      (multiply_congr ((natCode_multiply two two).eqTrans (natCode_congr (by ipra_ring))) (.eqRefl _)))
  exact transitive (column _ _ _ _ _ _ _ hd h) (rationalLE_congr (.eqRefl _) e
    (multiply_monotone _ _ _ (natCode_nonnegative two) (add_monotone _ _ _ _ cap budget)))

#print axioms exact_close
#print axioms transfer
#print axioms point
#print axioms column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual
