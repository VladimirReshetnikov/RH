import IPRADerivations.Analysis.LinearAlgebra.Gram.RowSubspaceGram
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantDenominator

/-!
# A computed denominator cost for restricted terminal rows

An explicit common cell denominator of the actual restricted table gives
an integer Gaussian numerator over `E^N` for every selected minor.
The existing real Gram bound accepts the product of the reduced scalar
denominators, bounded by `(E^N)^2`. The result concerns finite Gaussian
rational arithmetic and carries a numerical denominator cost.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorDenominator

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalCommonDenominator
  (hasDen has_den_congr recode_has_den raw_den_le_square)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantDenominator
  (cellsHaveDen subst_cellsHaveDen cell_has_den_at determinant_has_den
    tableCommonDen table_common_den_positive table_cells_have_den
    tableLcmDen table_lcm_den_positive table_cells_have_lcm_den)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap right_map_shape)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalLE)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)
open TerminalRowMinor (rowMinor subst_rowMinor row_minor_at minorDet)
open TerminalRowGramDenominatorBound (minorDenominatorBound minorCommonDenominator)
open TerminalRowCoordinateSupport (ambientOmegaProduct)
open TerminalRowSubspaceGram
  (ambient_product_fraction_le_subspace_gram ambient_product_fraction_le_subspace_gram_at_common_denominator)
open TerminalRowWeightedGram (weightedGram)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Square of the common Gaussian denominator `E^N`, allowing both reduced scalar components. -/
def minorRawBound (E N : PTm n) : PTm n := pw E N * pw E N

theorem minor_raw_bound_positive (E N : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] le one (minorRawBound E N) :=
  Common.one_le_mul _ _ (pw_one_le hE N) (pw_one_le hE N)

private theorem selected_cells_have_den (A b N u E : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] cellsHaveDen A b N E) :
    Γ ⊢[PRAAx] cellsHaveDen (rowMinor A (digitRows b N u) N) N N E := by
  ipra_enter [hi,hj] with [hb,hE,h] using [subst_rowMinor,subst_digitRows,subst_cellsHaveDen]
  let b' := Syn.shift (Syn.shift b)
  let u' := Syn.shift (Syn.shift u)
  have hr := lt_congr (digit_rows_at b' u' hi).eqSymm (.eqRefl _)
    (Foundations.FiniteSetExponential.dg_lt (Common.pos_of_one_le hb) (var 1) u')
  exact has_den_congr (row_minor_at _ _ hi hj).eqSymm (.eqRefl _)
    (recode_has_den _ _ hE (cell_has_den_at _ _ _ _ _ _ h hr hj))

/-- Each digit is reduced modulo the positive row count, so any word
selects rows whose determinant is cleared by the same power. -/
theorem selected_minor_has_den (A b N u E : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] cellsHaveDen A b N E) :
    Γ ⊢[PRAAx] hasDen (minorDet A b N u) (pw E N) :=
  determinant_has_den _ _ _ hE (selected_cells_have_den A b N u E hb hE h)

theorem selected_minor_has_lcm_den (A b N u : PTm n) (hA : Γ ⊢[PRAAx] shape A b N)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] hasDen (minorDet A b N u) (pw (tableLcmDen A) N) :=
  selected_minor_has_den A b N u _ hb (table_lcm_den_positive A) (table_cells_have_lcm_den A b N hA)

/-- Compatibility form with a redundant word bound. Use `selected_minor_has_lcm_den` for arbitrary words. -/
@[deprecated_arg hj _hj (since := "2026-12-21")]
theorem supported_minor_has_lcm_den (A R N j : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hR : Γ ⊢[PRAAx] le one R) (_hj : Γ ⊢[PRAAx] lt j (pw R N)) :
    Γ ⊢[PRAAx] hasDen (minorDet A R N j) (pw (tableLcmDen A) N) :=
  selected_minor_has_lcm_den A R N j hA hR

#print axioms selected_minor_has_lcm_den

/-- The common entry denominator contributes one power per column to each actual minor. -/
theorem minor_common_denominator_of_cells (A b N E : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] cellsHaveDen A b N E) :
    Γ ⊢[PRAAx] minorCommonDenominator A b N (pw E N) := by
  ipra_enter [_hu] with [hb,hE,h] using [subst_cellsHaveDen,pw]
  exact selected_minor_has_den _ _ _ (var 0) _ hb hE h

/-- One common cell denominator supplies a raw denominator bound for every actual minor. -/
theorem minor_denominator_bound_of_cells (A b N E : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] cellsHaveDen A b N E) :
    Γ ⊢[PRAAx] minorDenominatorBound A b N (minorRawBound E N) := by
  ipra_enter [_hu,_hs] with [hb,hE,h] using [subst_cellsHaveDen,minorRawBound,pw]
  exact raw_den_le_square _ _ (pw_one_le hE _) (selected_minor_has_den _ _ _ (var 0) _ hb hE h)

/-- The finite ambient determinant bound using a single common denominator
of the actual restricted cells. -/
theorem ambient_product_fraction_le_subspace_gram_of_cells (w : PTm 2) (B W b N V x E : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] cellsHaveDen (rightMap B (transpose W N V) b V N) b N E) :
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V N x)) (factorial N * (minorRawBound E N * minorRawBound E N)))
      (fstT (scalarDet (weightedGram w (rightMap B (transpose W N V) b V N) b N x) N)) :=
  ambient_product_fraction_le_subspace_gram w B W b N V x (minorRawBound E N) hB hW hRank hb
    (minor_raw_bound_positive E N hE) (minor_denominator_bound_of_cells _ b N E hb hE h)

/-- A computed finite ambient Gram bound from the actual restricted table.
Its denominator cost uses the product of the entry denominators. -/
theorem ambient_product_fraction_le_subspace_gram_computed (w : PTm 2) (B W b N V x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b) :
    let A := rightMap B (transpose W N V) b V N
    let D := minorRawBound (tableCommonDen A) N
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V N x)) (factorial N * (D*D)))
      (fstT (scalarDet (weightedGram w A b N x) N)) :=
  ambient_product_fraction_le_subspace_gram_of_cells w B W b N V x _ hB hW hRank hb
    (table_common_den_positive _) (table_cells_have_den _ b N (right_map_shape B (transpose W N V) b V N))

/-- A common entry denominator E gives the finite factor N! · E^(2N). -/
theorem ambient_product_fraction_le_subspace_gram_of_common_cells (w : PTm 2) (B W b N V x E : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] cellsHaveDen (rightMap B (transpose W N V) b V N) b N E) :
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V N x)) (factorial N * (pw E N * pw E N)))
      (fstT (scalarDet (weightedGram w (rightMap B (transpose W N V) b V N) b N x) N)) :=
  ambient_product_fraction_le_subspace_gram_at_common_denominator w B W b N V x (pw E N) hB hW hRank hb
    (pw_one_le hE N) (minor_common_denominator_of_cells _ b N E hb hE h)

/-- The computed common-scale estimate on the original weighted restricted table. -/
theorem ambient_product_fraction_le_subspace_gram_computed_at_common_denominator
    (w : PTm 2) (B W b N V x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b) :
    let A := rightMap B (transpose W N V) b V N
    let D := pw (tableCommonDen A) N
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V N x)) (factorial N * (D*D)))
      (fstT (scalarDet (weightedGram w A b N x) N)) :=
  ambient_product_fraction_le_subspace_gram_of_common_cells w B W b N V x _ hB hW hRank hb
    (table_common_den_positive _) (table_cells_have_den _ b N (right_map_shape B (transpose W N V) b V N))

/-- The finite ambient Gram bound using the computed lcm of the scalar
denominators in the actual restricted table. -/
theorem ambient_product_fraction_le_subspace_gram_computed_lcm
    (w : PTm 2) (B W b N V x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b) :
    let A := rightMap B (transpose W N V) b V N
    let D := pw (tableLcmDen A) N
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V N x)) (factorial N * (D*D)))
      (fstT (scalarDet (weightedGram w A b N x) N)) :=
  ambient_product_fraction_le_subspace_gram_of_common_cells w B W b N V x _ hB hW hRank hb
    (table_lcm_den_positive _) (table_cells_have_lcm_den _ b N (right_map_shape B (transpose W N V) b V N))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorDenominator

namespace LeanProofs.IPRA.Analysis.GaussianRowMinor

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorDenominator
  (selected_minor_has_den selected_minor_has_lcm_den)

end LeanProofs.IPRA.Analysis.GaussianRowMinor
