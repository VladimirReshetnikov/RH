import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowWeightedGram
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicFactorBounds
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation

/-!
# Entry bounds and variation of the weighted Gram matrix

Two observations of the same row-indexed columns use the same weights.
A uniform Euclidean bound on the entries gives a uniform Gram entry
bound. A uniform rational entry error gives a Gram entry error with
the same denominator.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramVariation

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram subst_weightedGram weightedAdjoint subst_weightedAdjoint weighted_adjoint_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalConjugation (point point_bound point_distance)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianNameRingLaws (product_right_error)
open GaussianNameArithmetic (product_distance)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianCharacteristicFactorBounds (entryBounds entryDistances)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowBound (A r N R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    bounded (cell (Syn.shift A) (Syn.shift r) (var 0)) (Syn.shift R) one)

ipra_subst rowBound [subst_lt, subst_bounded, subst_cell, PTm.subst_zero, PTm.subst_succ,
  Syn.subst_shift, Syn.shift_subst]

/-- The uniform unit-denominator bound on all observed entries. -/
def entriesBounded (A b N R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift b) ⟶ rowBound (Syn.shift A) (var 0) (Syn.shift N) (Syn.shift R))

ipra_subst entriesBounded [subst_lt, subst_rowBound, Syn.subst_shift, Syn.shift_subst]

def rowClose (A B r N C D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ distanceBounded
    (cell (Syn.shift A) (Syn.shift r) (var 0)) (cell (Syn.shift B) (Syn.shift r) (var 0))
    (Syn.shift C) (Syn.shift D))

ipra_subst rowClose [subst_lt, subst_distanceBounded, subst_cell, Syn.subst_shift, Syn.shift_subst]

/-- Corresponding observed entries differ by at most C/D. -/
def entriesClose (A B b N C D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift b) ⟶
    rowClose (Syn.shift A) (Syn.shift B) (var 0) (Syn.shift N) (Syn.shift C) (Syn.shift D))

ipra_subst entriesClose [subst_lt, subst_rowClose, Syn.subst_shift, Syn.shift_subst]

/-- The original natural row weights are uniformly bounded by W. -/
def weightsBounded (w : PTm 2) (b x W : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift b) ⟶ le (inst2 w (var 0) (Syn.shift x)) (Syn.shift W))

ipra_subst weightsBounded [subst_lt, subst_le, subst_inst2, Syn.subst_shift, Syn.shift_subst]

theorem entry_bound_at (A b N R r j : PTm n) (h : Γ ⊢[PRAAx] entriesBounded A b N R)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] bounded (cell A r j) R one :=
  .impE (by simpa only [rowBound, Fm.subst_imp, subst_lt, subst_bounded, subst_cell, PTm.subst_succ, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
    (.impE (by simpa only [entriesBounded, Fm.subst_imp, subst_lt, subst_rowBound, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using h.allE r) hr : Γ ⊢[PRAAx] rowBound A r N R).allE j) hj

theorem entry_close_at (A B b N C D r j : PTm n) (h : Γ ⊢[PRAAx] entriesClose A B b N C D)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] distanceBounded (cell A r j) (cell B r j) C D :=
  .impE (by simpa only [rowClose, Fm.subst_imp, subst_lt, subst_distanceBounded, subst_cell,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
    (.impE (by simpa only [entriesClose, Fm.subst_imp, subst_lt, subst_rowClose, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using h.allE r) hr : Γ ⊢[PRAAx] rowClose A B r N C D).allE j) hj

theorem weight_bound_at (w : PTm 2) (b x W r : PTm n) (h : Γ ⊢[PRAAx] weightsBounded w b x W)
    (hr : Γ ⊢[PRAAx] lt r b) : Γ ⊢[PRAAx] le (inst2 w r x) W :=
  .impE (by simpa only [weightsBounded, Fm.subst_imp, subst_lt, subst_le, subst_inst2, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h.allE r) hr

/-- Unit row weights use the bound one. -/
theorem unit_weights_bounded (b x : PTm n) : Γ ⊢[PRAAx] weightsBounded (one : PTm 2) b x one := by
  refine .allI (.impI ?_)
  simp only [inst2, PTm.subst_succ, PTm.subst_zero, Syn.shift]
  exact le_refl one

private theorem gram_term_at (w : PTm 2) (A b N x i j r : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] inst2 scalarBody r (scalarData (weightedAdjoint w A b N x) A i j) ≐
      qmul (qmul (naturalPoint (inst2 w r x)) (point (cell A r i))) (cell A r j) :=
  (scalar_body_at (weightedAdjoint w A b N x) A i j r).eqTrans
    (qmul_congr (weighted_adjoint_at w A b N x hi hr) (.eqRefl _))

private theorem gram_row_bound (w : PTm 2) (A b N x R W i j : PTm n)
    (hA : Γ ⊢[PRAAx] entriesBounded A b N R) (hw : Γ ⊢[PRAAx] weightsBounded w b x W)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] summandsBounded scalarBody b (scalarData (weightedAdjoint w A b N x) A i j) (W*(R*R)) one := by
  ipra_enter [hr] with [a := hA, weight := hw] using [subst_entriesBounded, subst_weightsBounded]
  let sh (u : PTm n) := Syn.shift u
  let Δ := lt (var 0) (sh b) :: Γ.map Fm.shift
  have hi' : Δ ⊢[PRAAx] lt (sh i) (sh N) := (Order.shift_lt hi).wk
  simpa only [Δ, sh, Syn.shift, subst_scalarData, subst_weightedAdjoint,
    PTm.subst_mul, PTm.subst_succ, PTm.subst_zero] using
    bound_congr (gram_term_at w (sh A) (sh b) (sh N) (sh x) (sh i) (sh j) (var 0) hi' hr).eqSymm
      (mul_assoc (sh W) (sh R) (sh R)) (.eqRefl _)
      (bounded_product_one (bounded_product_one
        (bounded_radius_mono_one (weight_bound_at w (sh b) (sh x) (sh W) (var 0) weight hr)
          (natural_point_bound (inst2 w (var 0) (sh x))))
        (point_bound _ _ _ (le_refl one) (entry_bound_at (sh A) (sh b) (sh N) (sh R) (var 0) (sh i) a hr hi')))
        (entry_bound_at (sh A) (sh b) (sh N) (sh R) (var 0) (sh j) a hr (Order.shift_lt hj).wk))

/-- Uniform observed-entry magnitude gives a bound on each actual weighted Gram cell. -/
theorem weighted_gram_entry_bound (w : PTm 2) (A b N x R W i j : PTm n)
    (hA : Γ ⊢[PRAAx] entriesBounded A b N R) (hw : Γ ⊢[PRAAx] weightsBounded w b x W)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] bounded (cell (weightedGram w A b N x) i j) (b*(W*(R*R))) one :=
  bound_congr (right_map_cell (weightedAdjoint w A b N x) A N b N i j hi hj).eqSymm (.eqRefl _) (.eqRefl _)
    (uniform_sum_bound scalarBody b (scalarData (weightedAdjoint w A b N x) A i j) (W*(R*R)) one
      (le_refl one) (gram_row_bound w A b N x R W i j hA hw hi hj))

private theorem gram_row_distance (w : PTm 2) (A B b N x R W C D i j : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] entriesBounded A b N R)
    (hB : Γ ⊢[PRAAx] entriesBounded B b N R) (h : Γ ⊢[PRAAx] entriesClose A B b N C D)
    (hw : Γ ⊢[PRAAx] weightsBounded w b x W) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] termsDistance scalarBody scalarBody b (scalarData (weightedAdjoint w A b N x) A i j)
      (scalarData (weightedAdjoint w B b N x) B i j) (W*(C*R+R*C)) D := by
  ipra_enter [hr] with [a := hA, Bbound := hB, close := h, weight := hw] using [subst_entriesBounded,
    subst_entriesClose, subst_weightsBounded]
  let sh (u : PTm n) := Syn.shift u
  let Δ := lt (var 0) (sh b) :: Γ.map Fm.shift
  have d : Δ ⊢[PRAAx] le one (sh D) := (Order.shift_one_le hD).wk
  have hi' : Δ ⊢[PRAAx] lt (sh i) (sh N) := (Order.shift_lt hi).wk
  have hj' : Δ ⊢[PRAAx] lt (sh j) (sh N) := (Order.shift_lt hj).wk
  have wt : Δ ⊢[PRAAx] bounded (naturalPoint (inst2 w (var 0) (sh x))) (sh W) one :=
    bounded_radius_mono_one (weight_bound_at w (sh b) (sh x) (sh W) (var 0) weight hr)
      (natural_point_bound (inst2 w (var 0) (sh x)))
  simpa only [Δ, sh, Syn.shift, subst_scalarData, subst_weightedAdjoint, PTm.subst_mul, PTm.subst_add] using
    distance_congr (gram_term_at w (sh A) (sh b) (sh N) (sh x) (sh i) (sh j) (var 0) hi' hr).eqSymm
      (gram_term_at w (sh B) (sh b) (sh N) (sh x) (sh i) (sh j) (var 0) hi' hr).eqSymm
      (by ipra_ring : Δ ⊢[PRAAx] sh W*sh C*sh R+sh W*sh R*sh C ≐ sh W*(sh C*sh R+sh R*sh C)) (.eqRefl (sh D))
      (product_distance _ _ _ _ (sh W*sh C) (sh C) (sh D) (sh R) (sh W*sh R) d
        (product_right_error _ _ _ (sh C) (sh D) (sh R) (sh W) d
          (point_distance _ _ _ _ d (entry_close_at (sh A) (sh B) (sh b) (sh N) (sh C) (sh D) (var 0) (sh i) close hr hi'))
          (point_bound _ _ _ (le_refl one) (entry_bound_at (sh A) (sh b) (sh N) (sh R) (var 0) (sh i) a hr hi')) wt)
        (entry_close_at (sh A) (sh B) (sh b) (sh N) (sh C) (sh D) (var 0) (sh j) close hr hj')
        (entry_bound_at (sh A) (sh b) (sh N) (sh R) (var 0) (sh j) a hr hj')
        (bounded_product_one wt (point_bound _ _ _ (le_refl one)
          (entry_bound_at (sh B) (sh b) (sh N) (sh R) (var 0) (sh i) Bbound hr hi'))))

/-- The original common weights propagate the observed entry error with the same denominator. -/
theorem weighted_gram_entry_distance (w : PTm 2) (A B b N x R W C D i j : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] entriesBounded A b N R)
    (hB : Γ ⊢[PRAAx] entriesBounded B b N R) (h : Γ ⊢[PRAAx] entriesClose A B b N C D)
    (hw : Γ ⊢[PRAAx] weightsBounded w b x W) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] distanceBounded (cell (weightedGram w A b N x) i j) (cell (weightedGram w B b N x) i j)
      (b*(W*(C*R+R*C))) D :=
  distance_congr (right_map_cell (weightedAdjoint w A b N x) A N b N i j hi hj).eqSymm
    (right_map_cell (weightedAdjoint w B b N x) B N b N i j hi hj).eqSymm (.eqRefl _) (.eqRefl _)
    (sum_distance scalarBody scalarBody b (scalarData (weightedAdjoint w A b N x) A i j)
      (scalarData (weightedAdjoint w B b N x) B i j) (W*(C*R+R*C)) D hD
      (gram_row_distance w A B b N x R W C D i j hD hA hB h hw hi hj))

/-- Supply the actual square table's uniform magnitude bounds to the determinant argument. -/
theorem weighted_gram_entry_bounds (w : PTm 2) (A b N x R W : PTm n)
    (hA : Γ ⊢[PRAAx] entriesBounded A b N R) (hw : Γ ⊢[PRAAx] weightsBounded w b x W) :
    Γ ⊢[PRAAx] entryBounds (weightedGram w A b N x) N (b*(W*(R*R))) := by
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (t : PTm n) := Syn.shift (Syn.shift t)
  let Δ := lt (var 0) (sh N) :: (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  have i : Δ ⊢[PRAAx] lt (var 1) (sh N) :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have A' : Δ ⊢[PRAAx] entriesBounded (sh A) (sh b) (sh N) (sh R) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_entriesBounded, List.map_cons] using hA.shift.wk.shift.wk
  have w' : Δ ⊢[PRAAx] weightsBounded w (sh b) (sh x) (sh W) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_weightsBounded, List.map_cons] using hw.shift.wk.shift.wk
  simpa only [Δ, sh, Syn.shift, subst_weightedGram, PTm.subst_mul, Syn.subst_var, Fin.succ_zero_eq_one] using
    weighted_gram_entry_bound w (sh A) (sh b) (sh N) (sh x) (sh R) (sh W) (var 1) (var 0) A' w' i Prf.hyp0

/-- Supply the original Gram table's entry distances to the determinant argument. -/
theorem weighted_gram_entry_distances (w : PTm 2) (A B b N x R W C D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] entriesBounded A b N R)
    (hB : Γ ⊢[PRAAx] entriesBounded B b N R) (h : Γ ⊢[PRAAx] entriesClose A B b N C D)
    (hw : Γ ⊢[PRAAx] weightsBounded w b x W) :
    Γ ⊢[PRAAx] entryDistances (weightedGram w A b N x) (weightedGram w B b N x) N (b*(W*(C*R+R*C))) D := by
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (t : PTm n) := Syn.shift (Syn.shift t)
  let Δ := lt (var 0) (sh N) :: (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  have i : Δ ⊢[PRAAx] lt (var 1) (sh N) :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have A' : Δ ⊢[PRAAx] entriesBounded (sh A) (sh b) (sh N) (sh R) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_entriesBounded, List.map_cons] using hA.shift.wk.shift.wk
  have B' : Δ ⊢[PRAAx] entriesBounded (sh B) (sh b) (sh N) (sh R) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_entriesBounded, List.map_cons] using hB.shift.wk.shift.wk
  have e : Δ ⊢[PRAAx] entriesClose (sh A) (sh B) (sh b) (sh N) (sh C) (sh D) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_entriesClose, List.map_cons] using h.shift.wk.shift.wk
  have w' : Δ ⊢[PRAAx] weightsBounded w (sh b) (sh x) (sh W) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_weightsBounded, List.map_cons] using hw.shift.wk.shift.wk
  simpa only [Δ, sh, Syn.shift, subst_weightedGram, PTm.subst_mul, PTm.subst_add, Syn.subst_var,
    Fin.succ_zero_eq_one] using
    weighted_gram_entry_distance w (sh A) (sh B) (sh b) (sh N) (sh x) (sh R) (sh W) (sh C) (sh D)
      (var 1) (var 0) (Order.shift_one_le (Order.shift_one_le hD).wk).wk A' B' e w' i Prf.hyp0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramVariation
