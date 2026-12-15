import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramCertificate
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReconstruction
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-! # Schur-complement `Uᵀ D U` factorization of positive-definite symmetric matrices

Any symmetric `m × m` rational matrix `H` whose Schur-complement pivots `pivot H m k`
(`k < m`) are strictly positive admits a constructive Cholesky-type factorization
`H = Lᵀ D₀ L` in the form of `RationalGramCertificate`:
- `U = unitFactor H m` is unit upper triangular,
- `L = scaledFactor H m` clears the pivot denominators so that
- `w = pivotWeight` supplies positive natural weights (`1 ≤ w_k`),
- `L` is upper triangular with nonzero diagonal entries (hence `nonzero (det L m)`), and
- `sameCells H (certified pivotWeight (scaledFactor H m) m (pairT H m)) m`.

Together with `RationalGramCertificate.factored_nonzero`, this proves directly that every
symmetric rational matrix with positive Schur pivots is nonsingular, without requiring a
user-supplied frame `L` or weight function `w`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalSymmetricFactorization

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedGram
  (weightedAdjoint weighted_adjoint_at weightedGram subst_weightedAdjoint)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr point_embed subst_point)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalHorner (qzero qmul qmul_canonical subst_qmul)
open GaussianRationalMatrixFiniteSums (matrixProduct scalarDot scalarData scalarBody
  scalar_body_at product_lookup subst_scalarData)
open GaussianRationalMonicReconstruction (spike spikeBody spikeData spikeSum spike_body_at
  spike_hit spike_miss spike_sum active_on)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianScalarColumnSelection (cell_congr)
open RationalAlgebra (add_congr add_associative add_commutative multiply_congr
  multiply_associative multiply_commutative positive_product)
open RationalArgmin (rationalEq subst_rationalEq denominator_positive)
open RationalArithmetic (add multiply negative recode add_value multiply_value recode_value
  add_guard multiply_guard recode_guard product_denominator_positive subst_add subst_multiply)
open RationalDivision (subtract divide positive subst_subtract subst_divide subst_positive
  rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode
  recode_eq_of_rationalEq add_rationalEq_congr multiply_rationalEq_congr subtract_rationalEq_congr
  rationalEq_add_congr rationalEq_multiply_congr rationalEq_subtract_congr
  add_zero_left add_zero_right add_subtract_cancel_left subtract_self subtract_zero_right
  multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right
  multiply_reciprocal_right divide_self divide_zero_left divide_multiply_right
  mul_divide_mul_cancel positive_nonzero positive_scaled_weight)
open RationalFiniteSum (canonical_equal)
open RationalGaussianEmbedding (scalarZero scalarOne embed embed_congr embed_equal embed_eq_iff
  embed_zero embed_multiply embed_canonical subst_scalarZero subst_scalarOne subst_embed
  scalar_recode_zero scalar_recode_equal)
open RationalGramCertificate (sameCells sameRow factored_nonzero subst_sameCells subst_sameRow)
open RationalGramDiagonal (weightList metric positiveWeights certified weight_entry
  subst_positiveWeights subst_certified subst_metric subst_weightList)
open RationalGramHadamard (weight weight_at)
open RationalMatrixProductDeterminant (product_cell_embedding subst_product)
open RationalNormalForm (wellFormed normalize_well_formed normalize_fixed_point)
open RationalPrimeValuation (nonzero subst_nonzero value_of_representation value_multiply congr_value)
open RationalRepresentations (represents_self represents_add represents_multiply)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalTriangularDeterminant (upperTriangular upperTriangularRow unitDiagonal nonzeroDiagonal
  rowScale row_scale_cell row_scale_upper_triangular_nonzero subst_upperTriangular subst_unitDiagonal
  subst_nonzeroDiagonal subst_rowScale)

open private diagonalEntry diagonal_cell from
  IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitPlaceComparison
open private natural_point_embed from IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramDiagonal

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Symmetry and zero-prefix bounded formulas -/

/-- Row `i` of `H` is symmetric at column indices `< m`. -/
def symmetricRow (H m i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    rationalEq (cell (Syn.shift H) (Syn.shift i) (var 0))
      (cell (Syn.shift H) (var 0) (Syn.shift i)))

/-- `H` is symmetric on the `m × m` square grid (`H_{ij} = H_{ji}`). -/
def symmetric (H m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ symmetricRow (Syn.shift H) (Syn.shift m) (var 0))

ipra_subst symmetricRow [subst_rationalEq, subst_cell, Syn.subst_shift, Syn.shift_subst]
ipra_subst symmetric [subst_symmetricRow, Syn.subst_shift, Syn.shift_subst]

theorem symmetric_at {H m i j : PTm n} (h : Γ ⊢[PRAAx] symmetric H m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell H i j) (cell H j i) := by
  have row : Γ ⊢[PRAAx] symmetricRow H m i := by
    ipra_elim h at i with [hi] using [symmetric]
  ipra_elim row at j with [hj] using [symmetricRow]

/-- Row `i` of `R` is zero across columns `< m`. -/
def zeroRow (R m i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    rationalEq (cell (Syn.shift R) (Syn.shift i) (var 0)) scalarZero)

/-- The first `t` rows of `R` are zero across columns `< m`. -/
def zeroPrefix (R m t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift t) ⟶ zeroRow (Syn.shift R) (Syn.shift m) (var 0))

ipra_subst zeroRow [subst_rationalEq, subst_cell, subst_scalarZero, Syn.subst_shift, Syn.shift_subst]
ipra_subst zeroPrefix [subst_zeroRow, Syn.subst_shift, Syn.shift_subst]

theorem zero_prefix_at {R m t i j : PTm n} (h : Γ ⊢[PRAAx] zeroPrefix R m t)
    (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell R i j) scalarZero := by
  have row : Γ ⊢[PRAAx] zeroRow R m i := by
    ipra_elim h at i with [hi] using [zeroPrefix]
  ipra_elim row at j with [hj] using [zeroRow]

/-- Bounded-syntax representation of `rationalEq a b`. -/
def rationalEqSyntax (a b : PTm n) : BFm n := .eq (RationalArgmin.left a b) (RationalArgmin.left b a)

/-- Bounded-syntax representation of `symmetric H m`. -/
def symmetricSyntax (H m : PTm n) : BFm n :=
  .all m (.all (Syn.shift m)
    (rationalEqSyntax (cell (Syn.shift (Syn.shift H)) (var 1) (var 0))
      (cell (Syn.shift (Syn.shift H)) (var 0) (var 1))))

theorem symmetric_formula (H m : PTm n) : formula (symmetricSyntax H m) = symmetric H m := rfl

/-- Bounded-syntax representation of `zeroPrefix R m t`. -/
def zeroPrefixSyntax (R m t : PTm n) : BFm n :=
  .all t (.all (Syn.shift m)
    (rationalEqSyntax (cell (Syn.shift (Syn.shift R)) (var 1) (var 0)) scalarZero))

theorem zeroPrefix_formula (R m t : PTm n) : formula (zeroPrefixSyntax R m t) = zeroPrefix R m t := rfl

/-! ## Schur-complement step and residual matrices -/

private def schurStepBody : PTm 3 :=
  subtract (cell (fstT (var 2)) (var 0) (var 1))
    (divide
      (multiply (cell (fstT (var 2)) (sndT (var 2)) (var 0))
        (cell (fstT (var 2)) (sndT (var 2)) (var 1)))
      (cell (fstT (var 2)) (sndT (var 2)) (sndT (var 2))))

/-- One Schur-complement elimination step eliminating row/column `k` from `R` (`m × m`). -/
def schurStep (R m k : PTm n) : PTm n := table schurStepBody m m (pairT R k)
ipra_subst schurStep [subst_table, subst_pairT]

theorem schur_step_congr {R R' m m' k k' : PTm n}
    (hR : Γ ⊢[PRAAx] R ≐ R') (hm : Γ ⊢[PRAAx] m ≐ m') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] schurStep R m k ≐ schurStep R' m' k' := by
  ipra_congr (schurStep (var 0) (var 1) (var 2) : PTm 3) with [hR, hm, hk]

theorem schur_step_cell (R m k i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (schurStep R m k) i j ≐
      subtract (cell R i j)
        (divide (multiply (cell R k i) (cell R k j)) (cell R k k)) := by
  refine (table_lookup schurStepBody m m (pairT R k) i j hi hj).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 schurStepBody i j (pairT R k) ≐ _
  simp only [schurStepBody, inst3, subst_subtract, subst_divide, subst_multiply, subst_cell,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (subtract (cell (var 0) (var 1) (var 2))
    (divide (multiply (cell (var 0) (var 3) (var 1)) (cell (var 0) (var 3) (var 2)))
      (cell (var 0) (var 3) (var 3))) : PTm 4)
    with [fst_pair R k, .eqRefl i, .eqRefl j, snd_pair R k]
    using [subst_subtract, subst_divide, subst_multiply, subst_cell]

private def resBaseBody : PTm 1 := fstT (var 0)
private def resStepBody : PTm 3 := schurStep (var 1) (sndT (var 2)) (var 0)
private def resF : PR 2 := rec2 resBaseBody resStepBody

/-- `t`-th Schur-complement residual matrix of the `m × m` matrix `H`. -/
def residual (H m t : PTm n) : PTm n := ap2 resF t (pairT H m)
ipra_subst residual [subst_ap2, subst_pairT]

theorem residual_congr {H H' m m' t t' : PTm n}
    (hH : Γ ⊢[PRAAx] H ≐ H') (hm : Γ ⊢[PRAAx] m ≐ m') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] residual H m t ≐ residual H' m' t' := by
  ipra_congr (residual (var 0) (var 1) (var 2) : PTm 3) with [hH, hm, ht]

theorem residual_zero (H m : PTm n) : Γ ⊢[PRAAx] residual H m zero ≐ H := by
  have e := rec2_zero (Γ := Γ) resBaseBody resStepBody (pairT H m)
  simp only [resBaseBody, subst_fstT, Syn.subst_var] at e
  exact e.eqTrans (fst_pair H m)

theorem residual_succ (H m t : PTm n) :
    Γ ⊢[PRAAx] residual H m (succ t) ≐ schurStep (residual H m t) m t := by
  have e := rec2_succ (Γ := Γ) resBaseBody resStepBody t (pairT H m)
  simp only [resStepBody, subst_schurStep, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at e
  exact e.eqTrans (schur_step_congr (.eqRefl _) (snd_pair H m) (.eqRefl t))

/-- `k`-th Schur-complement pivot `(residual H m k)_{k, k}`. -/
def pivot (H m k : PTm n) : PTm n := cell (residual H m k) k k
ipra_subst pivot [subst_cell, subst_residual]

theorem pivot_congr {H H' m m' k k' : PTm n}
    (hH : Γ ⊢[PRAAx] H ≐ H') (hm : Γ ⊢[PRAAx] m ≐ m') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] pivot H m k ≐ pivot H' m' k' :=
  cell_congr (residual_congr hH hm hk) hk hk

/-- Every Schur-complement pivot `pivot H m k` (`k < m`) is nonzero. -/
def nonzeroPivots (H m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ nonzero (pivot (Syn.shift H) (Syn.shift m) (var 0)))

/-- Every Schur-complement pivot `pivot H m k` (`k < m`) is strictly positive. -/
def positivePivots (H m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ positive (pivot (Syn.shift H) (Syn.shift m) (var 0)))

ipra_subst nonzeroPivots [subst_nonzero, subst_pivot, Syn.subst_shift, Syn.shift_subst]
ipra_subst positivePivots [subst_positive, subst_pivot, Syn.subst_shift, Syn.shift_subst]

theorem nonzero_pivot_at {H m k : PTm n} (h : Γ ⊢[PRAAx] nonzeroPivots H m)
    (hk : Γ ⊢[PRAAx] lt k m) : Γ ⊢[PRAAx] nonzero (pivot H m k) := by
  ipra_elim h at k with [hk] using [nonzeroPivots]

theorem positive_pivot_at {H m k : PTm n} (h : Γ ⊢[PRAAx] positivePivots H m)
    (hk : Γ ⊢[PRAAx] lt k m) : Γ ⊢[PRAAx] positive (pivot H m k) := by
  ipra_elim h at k with [hk] using [positivePivots]

theorem positive_pivots_nonzero (H m : PTm n) (h : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] nonzeroPivots H m := by
  ipra_enter [hk] with [hp := h] using [nonzeroPivots, subst_positivePivots]
  exact positive_nonzero (positive_pivot_at hp hk)

/-! ## Rational helpers for Schur elimination and finite sums -/

private theorem div_mul_cancel_left (a b : PTm n) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] divide (multiply a b) a ≐ recode b := by
  have c1 : Γ ⊢[PRAAx] divide (multiply a b) a ≐ divide (multiply b a) a :=
    multiply_congr (multiply_commutative a b) (.eqRefl _)
  exact c1.eqTrans ((divide_multiply_right b a a).eqTrans
    ((multiply_congr (.eqRefl b) (divide_self a ha)).eqTrans (multiply_one_right b)))

/-- Finite rational sum over `0` terms has rational value `0`. -/
theorem sum_eq_zero_at (A : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (RationalFiniteSum.sum A zero x) scalarZero :=
  (embed_eq_iff (RationalFiniteSum.sum A zero x) scalarZero).iffMp
    ((RationalGaussianRealPart.embed_sum A zero x).eqTrans
      ((GaussianRationalFiniteSum.sum_zero _ _).eqTrans embed_zero.eqSymm))

/-- A finite rational sum whose terms `< N` are all rationally zero is rationally zero. -/
theorem sum_zero_of_all_zero (A : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rationalEq (RationalFiniteSum.term A (var 0) (Syn.shift x)) scalarZero)) :
    Γ ⊢[PRAAx] rationalEq (RationalFiniteSum.sum A N x) scalarZero := by
  let zB : PTm 2 := scalarZero
  have teq : Γ ⊢[PRAAx] RationalFiniteSum.termwiseEq A zB N x x := by
    refine .allI (.impI ?_)
    have e := h.allOpen.wk.impE Prf.hyp0
    simpa only [RationalFiniteSum.term, zB, inst2, subst_scalarZero] using e
  have sumExt := RationalFiniteSum.sum_ext A zB N x x teq
  have allZ : Γ ⊢[PRAAx] .all (rationalEq (RationalFiniteSum.sum zB (var 0) (Syn.shift x)) scalarZero) := by
    ipra_qfind (trivial) [subst_rationalEq, RationalFiniteSum.subst_sum, subst_scalarZero,
        Syn.subst_shift, Syn.shift_subst]
    · exact sum_eq_zero_at zB _
    · let Δ := rationalEq (RationalFiniteSum.sum zB (var 0) (Syn.shift x)) scalarZero :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] rationalEq (RationalFiniteSum.sum zB (var 0) (Syn.shift x)) scalarZero :=
        Prf.hyp0
      have eqS := RationalFiniteSum.sum_succ (Γ := Δ) zB (var 0) (Syn.shift x)
      have t0 : RationalFiniteSum.term zB (var 0) (Syn.shift x) = (scalarZero : PTm (n + 1)) := by
        simp [RationalFiniteSum.term, zB, inst2]
      have az : Δ ⊢[PRAAx]
          add (RationalFiniteSum.sum zB (var 0) (Syn.shift x)) scalarZero ≐ recode scalarZero :=
        (add_rationalEq_congr ih (rationalEq_refl scalarZero)).eqTrans (add_zero_left scalarZero)
      have step : Δ ⊢[PRAAx] add (RationalFiniteSum.sum zB (var 0) (Syn.shift x))
            (RationalFiniteSum.term zB (var 0) (Syn.shift x)) ≐ scalarZero := by
        rw [t0]
        exact az.eqTrans (scalar_recode_zero (n := n + 1))
      exact rationalEq_of_eq (eqS.eqTrans step)
  have hit : Γ ⊢[PRAAx] rationalEq (RationalFiniteSum.sum zB N x) scalarZero := by
    ipra_simpa_inst [subst_rationalEq, RationalFiniteSum.subst_sum, subst_scalarZero] using allZ.allE N
  exact rationalEq_trans (rationalEq_of_eq sumExt) hit

/-! ## Symmetry and zero-prefix invariance of residuals -/

/-- Every Schur-complement residual of a symmetric matrix remains symmetric (no pivot nonvanishing
assumption needed). -/
theorem residual_symmetric (H m t : PTm n) (hSym : Γ ⊢[PRAAx] symmetric H m) :
    Γ ⊢[PRAAx] symmetric (residual H m t) m := by
  let S : BFm (n + 1) :=
    symmetricSyntax (residual (Syn.shift H) (Syn.shift m) (var 0)) (Syn.shift m)
  have h0 : Γ ⊢[PRAAx] (formula S).subst (Syn.inst zero) := by
    have base : Γ ⊢[PRAAx] symmetric (residual H m zero) m := by
      unfold symmetric symmetricRow
      ipra_enter [hi, hj] with [hS := hSym] using [subst_symmetric, subst_residual, subst_rationalEq,
        subst_cell]
      let H' := Syn.shift (Syn.shift H)
      let m' := Syn.shift (Syn.shift m)
      let i' : PTm (n + 2) := var 1
      let j' : PTm (n + 2) := var 0
      exact rationalEq_trans
        (rationalEq_of_eq (cell_congr (residual_zero H' m') (.eqRefl i') (.eqRefl j')))
        (rationalEq_trans (symmetric_at hS hi hj)
          (rationalEq_symm (rationalEq_of_eq (cell_congr (residual_zero H' m') (.eqRefl j') (.eqRefl i')))))
    simpa only [S, symmetric_formula, subst_symmetric, subst_residual, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using base
  have hs : formula S :: Γ.map Fm.shift ⊢[PRAAx] (formula S).subst (repl (succ (var 0))) := by
    have ih : (formula S :: Γ.map Fm.shift) ⊢[PRAAx]
        symmetric (residual (Syn.shift H) (Syn.shift m) (var 0)) (Syn.shift m) := by
      simpa only [S, symmetric_formula] using Prf.hyp0
    have goal : (formula S :: Γ.map Fm.shift) ⊢[PRAAx]
        symmetric (residual (Syn.shift H) (Syn.shift m) (succ (var 0))) (Syn.shift m) := by
      unfold symmetric symmetricRow
      ipra_enter [hi, hj] with [ih₂ := ih] using [subst_symmetric, subst_residual, subst_rationalEq,
        subst_cell]
      let m₂ := Syn.shift (Syn.shift (Syn.shift m))
      let H₂ := Syn.shift (Syn.shift (Syn.shift H))
      let t₂ : PTm (n + 3) := var 2
      let i₂ : PTm (n + 3) := var 1
      let j₂ : PTm (n + 3) := var 0
      let R₂ := residual H₂ m₂ t₂
      have hs1 := (cell_congr (residual_succ H₂ m₂ t₂) (.eqRefl i₂) (.eqRefl j₂)).eqTrans
        (schur_step_cell R₂ m₂ t₂ i₂ j₂ hi hj)
      have hs2 := (cell_congr (residual_succ H₂ m₂ t₂) (.eqRefl j₂) (.eqRefl i₂)).eqTrans
        (schur_step_cell R₂ m₂ t₂ j₂ i₂ hj hi)
      have symIJ := symmetric_at ih₂ hi hj
      have subEq := subtract_rationalEq_congr symIJ (rationalEq_of_eq
        (multiply_congr (multiply_commutative (cell R₂ t₂ i₂) (cell R₂ t₂ j₂))
          (.eqRefl (RationalDivision.reciprocal (cell R₂ t₂ t₂)))))
      exact rationalEq_trans (rationalEq_of_eq hs1)
        (rationalEq_trans (rationalEq_of_eq subEq) (rationalEq_symm (rationalEq_of_eq hs2)))
    simpa only [S, symmetric_formula, subst_symmetric, subst_residual, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift] using goal
  have all : Γ ⊢[PRAAx] .all (formula S) := Foundations.BoundedSyntaxInduction.induction S h0 hs
  simpa only [S, symmetric_formula, subst_symmetric, subst_residual, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using all.allE t

/-- At elimination step `k < m`, the newly eliminated row `k` of `residual H m (succ k)` vanishes
at every column `j < m`. -/
theorem residual_row_zero_norm (H m k j : PTm n)
    (hk : Γ ⊢[PRAAx] lt k m) (hj : Γ ⊢[PRAAx] lt j m)
    (hpiv : Γ ⊢[PRAAx] nonzero (pivot H m k)) :
    Γ ⊢[PRAAx] rationalEq (cell (residual H m (succ k)) k j) scalarZero := by
  let R := residual H m k
  have hs : Γ ⊢[PRAAx] cell (residual H m (succ k)) k j ≐
      subtract (cell R k j) (divide (multiply (cell R k k) (cell R k j)) (cell R k k)) :=
    (cell_congr (residual_succ H m k) (.eqRefl _) (.eqRefl _)).eqTrans
      (schur_step_cell R m k k j hk hj)
  have cancel : Γ ⊢[PRAAx]
      divide (multiply (cell R k k) (cell R k j)) (cell R k k) ≐ recode (cell R k j) :=
    div_mul_cancel_left (cell R k k) (cell R k j) hpiv
  have cancelRat : Γ ⊢[PRAAx]
      rationalEq (divide (multiply (cell R k k) (cell R k j)) (cell R k k)) (cell R k j) :=
    rationalEq_trans (rationalEq_of_eq cancel) (rationalEq_recode _)
  have req : Γ ⊢[PRAAx]
      subtract (cell R k j) (divide (multiply (cell R k k) (cell R k j)) (cell R k k)) ≐
        subtract (cell R k j) (cell R k j) :=
    subtract_rationalEq_congr (rationalEq_refl _) cancelRat
  exact rationalEq_of_eq ((hs.eqTrans req).eqTrans (subtract_self _))

private def zeroPrefixLaw (H m t : PTm n) : Fm PTm n :=
  le t m ⟶ zeroPrefix (residual H m t) m t

ipra_subst zeroPrefixLaw [subst_le, subst_zeroPrefix, subst_residual]

private def zeroPrefixLawSyntax (H m t : PTm n) : BFm n :=
  .imp (.le t m) (zeroPrefixSyntax (residual H m t) m t)

private theorem zeroPrefixLaw_formula (H m t : PTm n) :
    formula (zeroPrefixLawSyntax H m t) = zeroPrefixLaw H m t := rfl

/-- Prefix zero-row invariance: for `t ≤ m`, all rows `i < t` of `residual H m t` are zero across
all columns `< m`. -/
theorem residual_zero_prefix (H m t : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hNZ : Γ ⊢[PRAAx] nonzeroPivots H m)
    (ht : Γ ⊢[PRAAx] le t m) :
    Γ ⊢[PRAAx] zeroPrefix (residual H m t) m t := by
  let S : BFm (n + 1) := zeroPrefixLawSyntax (Syn.shift H) (Syn.shift m) (var 0)
  have h0 : Γ ⊢[PRAAx] (formula S).subst (Syn.inst zero) := by
    have base : Γ ⊢[PRAAx] zeroPrefixLaw H m zero := by
      refine .impI (.allI (.impI ?_))
      have hlt : (lt (var 0) (Syn.shift zero) :: (le zero m :: Γ).map Fm.shift) ⊢[PRAAx]
          lt (var 0) zero := by
        simpa only [Syn.shift, PTm.subst_zero] using Prf.hyp0
      exact lt_zero_absurd _ hlt
    simpa only [S, zeroPrefixLaw_formula, subst_zeroPrefixLaw, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using base
  have hs : formula S :: Γ.map Fm.shift ⊢[PRAAx] (formula S).subst (repl (succ (var 0))) := by
    have ih : (formula S :: Γ.map Fm.shift) ⊢[PRAAx]
        zeroPrefixLaw (Syn.shift H) (Syn.shift m) (var 0) := by
      simpa only [S, zeroPrefixLaw_formula] using Prf.hyp0
    have hSym₁ : (formula S :: Γ.map Fm.shift) ⊢[PRAAx] symmetric (Syn.shift H) (Syn.shift m) := by
      simpa only [Fm.shift, Syn.shift, subst_symmetric] using hSym.shift.wk
    have hNZ₁ : (formula S :: Γ.map Fm.shift) ⊢[PRAAx] nonzeroPivots (Syn.shift H) (Syn.shift m) := by
      simpa only [Fm.shift, Syn.shift, subst_nonzeroPivots] using hNZ.shift.wk
    have goal : (formula S :: Γ.map Fm.shift) ⊢[PRAAx]
        zeroPrefixLaw (Syn.shift H) (Syn.shift m) (succ (var 0)) := by
      refine .impI ?_
      let Δ₁ := le (succ (var 0)) (Syn.shift m) :: (formula S :: Γ.map Fm.shift)
      have ht0 : Δ₁ ⊢[PRAAx] le (succ (var 0)) (Syn.shift m) := Prf.hyp0
      have ih' : Δ₁ ⊢[PRAAx] zeroPrefixLaw (Syn.shift H) (Syn.shift m) (var 0) := ih.wk
      have hSym' : Δ₁ ⊢[PRAAx] symmetric (Syn.shift H) (Syn.shift m) := hSym₁.wk
      have hNZ' : Δ₁ ⊢[PRAAx] nonzeroPivots (Syn.shift H) (Syn.shift m) := hNZ₁.wk
      unfold zeroPrefix zeroRow
      ipra_enter [hiSucc, hj] with [htSucc := ht0, ih₃ := ih', hSym₃ := hSym', hNZ₃ := hNZ']
        using [subst_le, subst_zeroPrefixLaw, subst_zeroPrefix, subst_residual, subst_symmetric,
          subst_nonzeroPivots, subst_rationalEq, subst_cell, subst_scalarZero]
      let m₃ := Syn.shift (Syn.shift (Syn.shift m))
      let H₃ := Syn.shift (Syn.shift (Syn.shift H))
      let t₃ : PTm (n + 3) := var 2
      let i₃ : PTm (n + 3) := var 1
      let j₃ : PTm (n + 3) := var 0
      let R₃ := residual H₃ m₃ t₃
      let Δ₃ := lt j₃ m₃ :: lt i₃ (succ t₃) :: le (succ t₃) m₃ ::
        ((formula S).subst (fun i => var i.succ)).subst (fun i => var i.succ) ::
        List.map (Fm.shift ∘ Fm.shift ∘ Fm.shift) Γ
      have htLt : Δ₃ ⊢[PRAAx] lt t₃ m₃ := by
        simpa only [Δ₃, Δ₁, m₃, t₃, i₃, j₃, lt, Fm.shift, Syn.shift, List.map_cons, List.map_map,
          Function.comp_def, subst_le, subst_lt, PTm.subst_succ, Syn.subst_var,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two] using htSucc
      have ihZP : Δ₃ ⊢[PRAAx] zeroPrefix R₃ m₃ t₃ := by
        have ih'₃ : Δ₃ ⊢[PRAAx] le t₃ m₃ ⟶ zeroPrefix R₃ m₃ t₃ := by
          simpa only [Δ₃, Δ₁, m₃, t₃, i₃, j₃, R₃, H₃, zeroPrefixLaw, Fm.shift, Syn.shift,
            List.map_cons, List.map_map, Function.comp_def, subst_le, subst_lt, subst_zeroPrefix,
            subst_residual, PTm.subst_succ, Syn.subst_var, Fin.succ_zero_eq_one,
            Fin.succ_one_eq_two] using ih₃
        exact ih'₃.impE (le_trans (le_succ_self t₃) htLt)
      have hSym'₃ : Δ₃ ⊢[PRAAx] symmetric H₃ m₃ := by
        simpa only [Δ₃, Δ₁, m₃, t₃, i₃, j₃, H₃, Fm.shift, Syn.shift, List.map_cons, List.map_map,
          Function.comp_def, subst_le, subst_lt, subst_symmetric, PTm.subst_succ, Syn.subst_var,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two] using hSym₃
      have hNZ'₃ : Δ₃ ⊢[PRAAx] nonzeroPivots H₃ m₃ := by
        simpa only [Δ₃, Δ₁, m₃, t₃, i₃, j₃, H₃, Fm.shift, Syn.shift, List.map_cons, List.map_map,
          Function.comp_def, subst_le, subst_lt, subst_nonzeroPivots, PTm.subst_succ,
          Syn.subst_var, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] using hNZ₃
      refine .orE (lt_or_eq_of_le ((succ_monus_succ i₃ t₃).eqSymm.eqTrans hiSucc)) ?_ ?_
      · -- Case `i₃ < t₃`
        have hiOld : (lt i₃ t₃ :: Δ₃) ⊢[PRAAx] lt i₃ t₃ := Prf.hyp0
        have hiLtM := lt_of_lt_of_le hiOld (le_trans (le_succ_self t₃) htLt.wk)
        have hRij := zero_prefix_at ihZP.wk hiOld hj.wk
        have hRit := zero_prefix_at ihZP.wk hiOld htLt.wk
        have hRti := rationalEq_trans
          (symmetric_at (residual_symmetric H₃ m₃ t₃ hSym'₃.wk) htLt.wk hiLtM) hRit
        have hDiv0 := rationalEq_of_eq
          ((multiply_congr
            ((multiply_rationalEq_congr hRti (rationalEq_refl (cell R₃ t₃ j₃))).eqTrans
              (multiply_zero_left (cell R₃ t₃ j₃)))
            (.eqRefl (RationalDivision.reciprocal (cell R₃ t₃ t₃)))).eqTrans
            (divide_zero_left (cell R₃ t₃ t₃)))
        have stepEq := (cell_congr (residual_succ H₃ m₃ t₃) (.eqRefl i₃) (.eqRefl j₃)).eqTrans
          (schur_step_cell R₃ m₃ t₃ i₃ j₃ hiLtM hj.wk)
        exact rationalEq_of_eq
          (stepEq.eqTrans ((subtract_rationalEq_congr hRij hDiv0).eqTrans (subtract_self _)))
      · -- Case `i₃ = t₃`
        have hiEq : ((i₃ ≐ t₃) :: Δ₃) ⊢[PRAAx] i₃ ≐ t₃ := Prf.hyp0
        have hpiv : ((i₃ ≐ t₃) :: Δ₃) ⊢[PRAAx] nonzero (pivot H₃ m₃ t₃) :=
          nonzero_pivot_at hNZ'₃.wk htLt.wk
        have zNorm := residual_row_zero_norm H₃ m₃ t₃ j₃ htLt.wk hj.wk hpiv
        exact rationalEq_trans
          (rationalEq_of_eq (cell_congr (.eqRefl _) hiEq (.eqRefl _))) zNorm
    simpa only [S, zeroPrefixLaw_formula, subst_zeroPrefixLaw, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift] using goal
  have all : Γ ⊢[PRAAx] .all (formula S) := Foundations.BoundedSyntaxInduction.induction S h0 hs
  have hit : Γ ⊢[PRAAx] zeroPrefixLaw H m t := by
    ipra_simpa_inst [S, zeroPrefixLaw_formula, subst_zeroPrefixLaw, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using all.allE t
  exact hit.impE ht

/-- Row `i < t` of residual `residual H m t` is zero across columns `j < m`. -/
theorem residual_zero_row (H m t i j : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hNZ : Γ ⊢[PRAAx] nonzeroPivots H m)
    (ht : Γ ⊢[PRAAx] le t m) (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell (residual H m t) i j) scalarZero :=
  zero_prefix_at (residual_zero_prefix H m t hSym hNZ ht) hi hj

/-- Column `j < t` of residual `residual H m t` is zero across rows `i < m`. -/
theorem residual_zero_col (H m t i j : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hNZ : Γ ⊢[PRAAx] nonzeroPivots H m)
    (ht : Γ ⊢[PRAAx] le t m) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] rationalEq (cell (residual H m t) i j) scalarZero :=
  rationalEq_trans (symmetric_at (residual_symmetric H m t hSym) hi (lt_of_lt_of_le hj ht))
    (residual_zero_row H m t j i hSym hNZ ht hj hi)

/-- After eliminating all `m` pivots, every entry `(i, j)` (`i, j < m`) of `residual H m m` is zero. -/
theorem residual_final_zero (H m i j : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hNZ : Γ ⊢[PRAAx] nonzeroPivots H m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell (residual H m m) i j) scalarZero :=
  residual_zero_row H m m i j hSym hNZ (le_refl m) hi hj

/-! ## Unit upper triangular factor `U` -/

private def unitFactorBody : PTm 3 :=
  divide
    (cell (residual (fstT (var 2)) (sndT (var 2)) (var 0)) (var 0) (var 1))
    (pivot (fstT (var 2)) (sndT (var 2)) (var 0))

/-- Unit upper triangular Schur factor `U`, with `U_{r, c} = R^{(r)}_{r, c} / pivot_r`. -/
def unitFactor (H m : PTm n) : PTm n := table unitFactorBody m m (pairT H m)
ipra_subst unitFactor [subst_table, subst_pairT]

theorem unit_factor_cell (H m r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] cell (unitFactor H m) r c ≐
      divide (cell (residual H m r) r c) (pivot H m r) := by
  refine (table_lookup unitFactorBody m m (pairT H m) r c hr hc).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 unitFactorBody r c (pairT H m) ≐ _
  simp only [unitFactorBody, inst3, subst_divide, subst_cell, subst_residual, subst_pivot,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (divide (cell (residual (var 0) (var 1) (var 2)) (var 2) (var 3))
    (pivot (var 0) (var 1) (var 2)) : PTm 4)
    with [fst_pair H m, snd_pair H m, .eqRefl r, .eqRefl c]
    using [subst_divide, subst_cell, subst_residual, subst_pivot]

/-- `unitFactor H m` is upper triangular (`U_{r, c} = 0` for `c < r < m`). -/
theorem unit_factor_upper_triangular (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hNZ : Γ ⊢[PRAAx] nonzeroPivots H m) :
    Γ ⊢[PRAAx] upperTriangular (unitFactor H m) m := by
  unfold upperTriangular upperTriangularRow
  ipra_enter [hr, hc, hcr] with [hSym' := hSym, hNZ' := hNZ]
    using [subst_unitFactor, subst_symmetric, subst_nonzeroPivots, subst_cell, subst_rationalEq,
      subst_scalarZero]
  let H' := Syn.shift (Syn.shift H)
  let m' := Syn.shift (Syn.shift m)
  let r' : PTm (n + 2) := var 1
  let c' : PTm (n + 2) := var 0
  have e := unit_factor_cell H' m' r' c' hr hc
  have z := residual_zero_col H' m' r' r' c' hSym' hNZ' (le_of_lt hr) hr hcr
  have div0 : _ ⊢[PRAAx] divide (cell (residual H' m' r') r' c') (pivot H' m' r') ≐ scalarZero :=
    (multiply_rationalEq_congr z (rationalEq_refl _)).eqTrans (multiply_zero_left _)
  exact rationalEq_of_eq (e.eqTrans div0)

/-- Every diagonal entry `U_{i, i}` (`i < m`) equals `1`. -/
theorem unit_factor_unit_diagonal (H m : PTm n) (hNZ : Γ ⊢[PRAAx] nonzeroPivots H m) :
    Γ ⊢[PRAAx] unitDiagonal (unitFactor H m) m := by
  unfold unitDiagonal
  ipra_enter [hi] with [hNZ' := hNZ]
    using [subst_unitFactor, subst_nonzeroPivots, subst_cell, subst_rationalEq, subst_scalarOne]
  let H' := Syn.shift H
  let m' := Syn.shift m
  let i' : PTm (n + 1) := var 0
  have e := unit_factor_cell H' m' i' i' hi hi
  have d := divide_self (pivot H' m' i') (nonzero_pivot_at hNZ' hi)
  exact rationalEq_of_eq (e.eqTrans d)

private theorem scalar_one_nonzero : Γ ⊢[PRAAx] nonzero (scalarOne : PTm n) :=
  (value_of_representation two scalarOne one (ZT.ofNat one) prime_two
    (le_congr (.eqRefl _) (Foundations.GapDecision.zabs_ofNat one).eqSymm (le_refl one))
    (le_refl one) (RationalIntegerNormalization.normalize_preserves_value (ZT.ofNat one) one (le_refl one))).andE₁

/-- Every diagonal entry `U_{i, i}` (`i < m`) is nonzero. -/
theorem unit_factor_nonzero_diagonal (H m : PTm n) (hNZ : Γ ⊢[PRAAx] nonzeroPivots H m) :
    Γ ⊢[PRAAx] nonzeroDiagonal (unitFactor H m) m := by
  unfold nonzeroDiagonal
  ipra_enter [hi] with [hNZ' := hNZ]
    using [subst_unitFactor, subst_nonzeroPivots, subst_cell, subst_nonzero]
  let H' := Syn.shift H
  let m' := Syn.shift m
  let i' : PTm (n + 1) := var 0
  have e := unit_factor_cell H' m' i' i' hi hi
  have d := divide_self (pivot H' m' i') (nonzero_pivot_at hNZ' hi)
  exact (congr_value two _ _ prime_two scalar_one_nonzero (rationalEq_of_eq (e.eqTrans d))).andE₁

/-! ## Natural-weight scaling and `scaledFactor` -/

/-- Natural weight `|num(p_k)| * den(p_k)` clearing the denominator of pivot `k` (`x = pairT H m`). -/
def pivotWeight : PTm 2 :=
  zabs (numeratorOf (pivot (fstT (var 1)) (sndT (var 1)) (var 0))) *
    denominatorOf (pivot (fstT (var 1)) (sndT (var 1)) (var 0))

/-- Row-scaling rational `1 / den(p_k)` matching `positive_scaled_weight` (`x = pairT H m`). -/
def pivotScale : PTm 2 :=
  RationalIntegerNormalization.normalize (ZT.ofNat one)
    (denominatorOf (pivot (fstT (var 1)) (sndT (var 1)) (var 0)))

/-- Row-scaled upper triangular rational factor `L` with `Lᵀ D_w L = H`. -/
def scaledFactor (H m : PTm n) : PTm n := rowScale pivotScale (unitFactor H m) m (pairT H m)
ipra_subst scaledFactor [subst_rowScale, subst_unitFactor, subst_pairT]

private def pivotWeightVal (a : PTm n) : PTm n := zabs (numeratorOf a) * denominatorOf a

private theorem subst_pivotWeightVal {k : ℕ} (σ : Fin n → PTm k) (a : PTm n) :
    Syn.subst σ (pivotWeightVal a) = pivotWeightVal (Syn.subst σ a) := by
  simp only [pivotWeightVal, PTm.subst_mul]
  rw [subst_zabs]
  simp only [subst_numeratorOf, subst_denominatorOf]

private theorem pivot_weight_val_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] pivotWeightVal a ≐ pivotWeightVal b := by
  ipra_congr (pivotWeightVal (var 0) : PTm 1) with [h] using [subst_pivotWeightVal]

theorem pivot_weight_at (H m k : PTm n) :
    Γ ⊢[PRAAx] inst2 pivotWeight k (pairT H m) ≐
      zabs (numeratorOf (pivot H m k)) * denominatorOf (pivot H m k) := by
  have eqL : inst2 pivotWeight k (pairT H m) =
      pivotWeightVal (pivot (fstT (pairT H m)) (sndT (pairT H m)) k) := by
    simp only [inst2, pivotWeight, pivotWeightVal, PTm.subst_mul]
    rw [subst_zabs]
    simp only [subst_numeratorOf, subst_denominatorOf, subst_pivot, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [eqL]
  exact pivot_weight_val_congr (pivot_congr (fst_pair H m) (snd_pair H m) (.eqRefl k))

theorem pivot_scale_at (H m k : PTm n) :
    Γ ⊢[PRAAx] inst2 pivotScale k (pairT H m) ≐
      RationalIntegerNormalization.normalize (ZT.ofNat one) (denominatorOf (pivot H m k)) := by
  have eqL : inst2 pivotScale k (pairT H m) =
      RationalIntegerNormalization.normalize (ZT.ofNat one)
        (denominatorOf (pivot (fstT (pairT H m)) (sndT (pairT H m)) k)) := by
    simp only [inst2, pivotScale, RationalIntegerNormalization.subst_normalize, ZT.subst,
      ZT.ofNat, PTm.subst_succ, PTm.subst_zero, subst_denominatorOf, subst_pivot, subst_fstT,
      subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [eqL]
  ipra_congr (RationalIntegerNormalization.normalize (ZT.ofNat one) (denominatorOf (var 0)) : PTm 1)
    with [pivot_congr (fst_pair H m) (snd_pair H m) (.eqRefl k)]
    using [RationalIntegerNormalization.subst_normalize, ZT.subst, ZT.ofNat, subst_denominatorOf]

theorem positive_pivots_weights (H m : PTm n) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] positiveWeights pivotWeight m (pairT H m) := by
  unfold positiveWeights
  ipra_enter [hk] with [hPos' := hPos] using [subst_positivePivots, subst_pairT]
  let H' := Syn.shift H
  let m' := Syn.shift m
  let k' : PTm (n + 1) := var 0
  have hp := positive_pivot_at hPos' hk
  have wPos := (positive_scaled_weight (pivot H' m' k') hp).andE₁
  exact le_congr (.eqRefl one) (pivot_weight_at H' m' k').eqSymm wPos

theorem positive_pivots_factor_nonzero (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] nonzero (determinant (scaledFactor H m) m) := by
  have hNZ := positive_pivots_nonzero H m hPos
  have hsNZ : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      nonzero (inst2 pivotScale (var 0) (Syn.shift (pairT H m)))) := by
    ipra_enter [hk] with [hPos' := hPos] using [subst_positivePivots, subst_pairT, subst_nonzero]
    let H' := Syn.shift H
    let m' := Syn.shift m
    let k' : PTm (n + 1) := var 0
    have hp := positive_pivot_at hPos' hk
    have sNZ := (positive_scaled_weight (pivot H' m' k') hp).andE₂.andE₁
    exact (congr_value two _ _ prime_two sNZ (rationalEq_of_eq (pivot_scale_at H' m' k'))).andE₁
  exact row_scale_upper_triangular_nonzero pivotScale (unitFactor H m) m (pairT H m) hsNZ
    (unit_factor_upper_triangular H m hSym hNZ) (unit_factor_nonzero_diagonal H m hNZ)

/-! ## Telescoping Cholesky identity -/

/-- Packed parameter tuple `(H, m, i, j)` for `choleskyTermBody`. -/
def choleskyData (H m i j : PTm n) : PTm n := pairT (pairT H m) (pairT i j)
ipra_subst choleskyData [subst_pairT]

/-- `k`-th Cholesky rank-1 rational summand `w_k * L_{k,i} * L_{k,j}`. -/
def choleskyTerm (H m i j k : PTm n) : PTm n :=
  multiply
    (multiply (natCode (inst2 pivotWeight k (pairT H m))) (cell (scaledFactor H m) k i))
    (cell (scaledFactor H m) k j)
ipra_subst choleskyTerm [subst_multiply, subst_natCode, subst_inst2, subst_pairT, subst_cell,
  subst_scaledFactor]

theorem cholesky_term_congr {H H' m m' i i' j j' k k' : PTm n}
    (hH : Γ ⊢[PRAAx] H ≐ H') (hm : Γ ⊢[PRAAx] m ≐ m') (hi : Γ ⊢[PRAAx] i ≐ i')
    (hj : Γ ⊢[PRAAx] j ≐ j') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] choleskyTerm H m i j k ≐ choleskyTerm H' m' i' j' k' := by
  ipra_congr (choleskyTerm (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hH, hm, hi, hj, hk]

/-- Body `(k, data) ↦ choleskyTerm H m i j k` for `RationalFiniteSum.sum`. -/
def choleskyTermBody : PTm 2 :=
  choleskyTerm (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Finite sum `∑_{k < t} w_k * L_{k, i} * L_{k, j}` reconstructing `H_{i, j}`. -/
def choleskySum (H m t i j : PTm n) : PTm n :=
  RationalFiniteSum.sum choleskyTermBody t (choleskyData H m i j)
ipra_subst choleskySum [RationalFiniteSum.subst_sum, subst_choleskyData]

theorem cholesky_term_at (H m i j k : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.term choleskyTermBody k (choleskyData H m i j) ≐
      choleskyTerm H m i j k := by
  have d1 : Γ ⊢[PRAAx] fstT (fstT (choleskyData H m i j)) ≐ H :=
    (congrFst (fst_pair (pairT H m) (pairT i j))).eqTrans (fst_pair H m)
  have d2 : Γ ⊢[PRAAx] sndT (fstT (choleskyData H m i j)) ≐ m :=
    (congrSnd (fst_pair (pairT H m) (pairT i j))).eqTrans (snd_pair H m)
  have d3 : Γ ⊢[PRAAx] fstT (sndT (choleskyData H m i j)) ≐ i :=
    (congrFst (snd_pair (pairT H m) (pairT i j))).eqTrans (fst_pair i j)
  have d4 : Γ ⊢[PRAAx] sndT (sndT (choleskyData H m i j)) ≐ j :=
    (congrSnd (snd_pair (pairT H m) (pairT i j))).eqTrans (snd_pair i j)
  have eqL : RationalFiniteSum.term choleskyTermBody k (choleskyData H m i j) =
      choleskyTerm (fstT (fstT (choleskyData H m i j))) (sndT (fstT (choleskyData H m i j)))
        (fstT (sndT (choleskyData H m i j))) (sndT (sndT (choleskyData H m i j))) k := by
    simp only [RationalFiniteSum.term, choleskyTermBody, inst2, subst_choleskyTerm, subst_fstT,
      subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [eqL]
  exact cholesky_term_congr d1 d2 d3 d4 (.eqRefl k)

private theorem prod_reassoc_scale (w s u v : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply w (multiply s u)) (multiply s v) ≐
      multiply (multiply (multiply s w) s) (multiply u v) := by
  have rl := represents_multiply (Γ := Γ) (multiply w (multiply s u)) (multiply s v) _ _ _ _
    (represents_multiply w (multiply s u) _ _ _ _
      (represents_self w)
      (represents_multiply s u _ _ _ _ (represents_self s) (represents_self u)))
    (represents_multiply s v _ _ _ _ (represents_self s) (represents_self v))
  have rr := represents_multiply (Γ := Γ) (multiply (multiply s w) s) (multiply u v) _ _ _ _
    (represents_multiply (multiply s w) s _ _ _ _
      (represents_multiply s w _ _ _ _ (represents_self s) (represents_self w))
      (represents_self s))
    (represents_multiply u v _ _ _ _ (represents_self u) (represents_self v))
  have dPosL : Γ ⊢[PRAAx]
      le one (denominatorOf w * (denominatorOf s * denominatorOf u) * (denominatorOf s * denominatorOf v)) :=
    positive_product
      (positive_product (denominator_positive w)
        (positive_product (denominator_positive s) (denominator_positive u)))
      (positive_product (denominator_positive s) (denominator_positive v))
  have dPosR : Γ ⊢[PRAAx]
      le one (denominatorOf s * denominatorOf w * denominatorOf s * (denominatorOf u * denominatorOf v)) :=
    positive_product
      (positive_product (positive_product (denominator_positive s) (denominator_positive w))
        (denominator_positive s))
      (positive_product (denominator_positive u) (denominator_positive v))
  refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (multiply_guard _ _) rl rr dPosL dPosR ?_
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  ring

private theorem cholesky_term_schur (H m i j k : PTm n)
    (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] rationalEq (choleskyTerm H m i j k)
      (divide (multiply (cell (residual H m k) k i) (cell (residual H m k) k j)) (pivot H m k)) := by
  let p := pivot H m k
  let wk := inst2 pivotWeight k (pairT H m)
  let sk := inst2 pivotScale k (pairT H m)
  let u := cell (unitFactor H m) k i
  let v := cell (unitFactor H m) k j
  have hpPos := positive_pivot_at hPos hk
  have hNZ := positive_nonzero hpPos
  have scaled := positive_scaled_weight p hpPos
  have hLki : Γ ⊢[PRAAx] cell (scaledFactor H m) k i ≐ multiply sk u :=
    row_scale_cell pivotScale (unitFactor H m) m (pairT H m) k i hk hi
  have hLkj : Γ ⊢[PRAAx] cell (scaledFactor H m) k j ≐ multiply sk v :=
    row_scale_cell pivotScale (unitFactor H m) m (pairT H m) k j hk hj
  have hTerm1 : Γ ⊢[PRAAx] choleskyTerm H m i j k ≐
      multiply (multiply (natCode wk) (multiply sk u)) (multiply sk v) :=
    multiply_congr (multiply_congr (.eqRefl _) hLki) hLkj
  have hTerm2 : Γ ⊢[PRAAx] choleskyTerm H m i j k ≐
      multiply (multiply (multiply sk (natCode wk)) sk) (multiply u v) :=
    hTerm1.eqTrans (prod_reassoc_scale (natCode wk) sk u v)
  have pw := pivot_weight_at (Γ := Γ) H m k
  have ps := pivot_scale_at (Γ := Γ) H m k
  have hsws : Γ ⊢[PRAAx] multiply (multiply sk (natCode wk)) sk ≐ recode p := by
    have e1 : Γ ⊢[PRAAx] multiply (multiply sk (natCode wk)) sk ≐
        multiply (multiply (RationalIntegerNormalization.normalize (ZT.ofNat one) (denominatorOf p))
          (natCode (zabs (numeratorOf p) * denominatorOf p)))
          (RationalIntegerNormalization.normalize (ZT.ofNat one) (denominatorOf p)) := by
      ipra_congr (multiply (multiply (var 0) (natCode (var 1))) (var 0) : PTm 2)
        with [ps, pw] using [subst_multiply, subst_natCode]
    exact e1.eqTrans scaled.andE₂.andE₂
  have hPivMul : Γ ⊢[PRAAx]
      multiply (multiply (multiply sk (natCode wk)) sk) (multiply u v) ≐
        multiply p (multiply u v) :=
    multiply_rationalEq_congr (rationalEq_trans (rationalEq_of_eq hsws) (rationalEq_recode p))
      (rationalEq_refl _)
  have hu : Γ ⊢[PRAAx] u ≐ divide (cell (residual H m k) k i) p := unit_factor_cell H m k i hk hi
  have hv : Γ ⊢[PRAAx] v ≐ divide (cell (residual H m k) k j) p := unit_factor_cell H m k j hk hj
  have hSub : Γ ⊢[PRAAx] multiply p (multiply u v) ≐
      multiply p (multiply (divide (cell (residual H m k) k i) p) (divide (cell (residual H m k) k j) p)) :=
    multiply_congr (.eqRefl _) (multiply_congr hu hv)
  exact rationalEq_of_eq
    ((hTerm2.eqTrans hPivMul).eqTrans (hSub.eqTrans (mul_divide_mul_cancel _ _ p hNZ)))

/-- At any stage `t ≤ m`, `choleskySum H m t i j + (residual H m t)_{i, j} = H_{i, j}`. -/
theorem cholesky_telescoping (H m t i j : PTm n)
    (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (ht : Γ ⊢[PRAAx] le t m) :
    Γ ⊢[PRAAx] rationalEq (add (choleskySum H m t i j) (cell (residual H m t) i j)) (cell H i j) := by
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift m) ⟶
      rationalEq (add (choleskySum (Syn.shift H) (Syn.shift m) (var 0) (Syn.shift i) (Syn.shift j))
        (cell (residual (Syn.shift H) (Syn.shift m) (var 0)) (Syn.shift i) (Syn.shift j)))
        (cell (Syn.shift H) (Syn.shift i) (Syn.shift j))) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_le, subst_rationalEq, subst_add, subst_choleskySum,
      subst_cell, subst_residual]
    · refine .impI ?_
      let Δ₀ := le zero m :: Γ
      have zSum := sum_eq_zero_at (Γ := Δ₀) choleskyTermBody (choleskyData H m i j)
      have zRes : Δ₀ ⊢[PRAAx] rationalEq (cell (residual H m zero) i j) (cell H i j) :=
        rationalEq_of_eq (cell_congr (residual_zero H m) (.eqRefl i) (.eqRefl j))
      have sumEq : Δ₀ ⊢[PRAAx]
          add (choleskySum H m zero i j) (cell (residual H m zero) i j) ≐ add scalarZero (cell H i j) :=
        add_rationalEq_congr zSum zRes
      exact rationalEq_trans (rationalEq_of_eq (sumEq.eqTrans (add_zero_left (cell H i j))))
        (rationalEq_recode _)
    · refine .impI ?_
      let t' : PTm (n + 1) := var 0
      let H' := Syn.shift H
      let m' := Syn.shift m
      let i' := Syn.shift i
      let j' := Syn.shift j
      let Δ := le (succ t') m' ::
        (le t' m' ⟶ rationalEq (add (choleskySum H' m' t' i' j') (cell (residual H' m' t') i' j'))
          (cell H' i' j')) ::
        Γ.map Fm.shift
      have htSucc : Δ ⊢[PRAAx] le (succ t') m' := Prf.hyp0
      have htLt : Δ ⊢[PRAAx] lt t' m' := htSucc
      have ih : Δ ⊢[PRAAx]
          rationalEq (add (choleskySum H' m' t' i' j') (cell (residual H' m' t') i' j'))
            (cell H' i' j') :=
        Prf.hyp1.impE (le_trans (le_succ_self t') htSucc)
      have hPos' : Δ ⊢[PRAAx] positivePivots H' m' := by
        have hS : (le t' m' ⟶ rationalEq (add (choleskySum H' m' t' i' j') (cell (residual H' m' t') i' j'))
            (cell H' i' j')) :: Γ.map Fm.shift ⊢[PRAAx] positivePivots H' m' := by
          simpa only [H', m', Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift.wk
        exact hS.wk
      have hi' : Δ ⊢[PRAAx] lt i' m' := by
        simpa only [Δ, i', m', Fm.shift, Syn.shift, subst_lt] using hi.shift.wk.wk
      have hj' : Δ ⊢[PRAAx] lt j' m' := by
        simpa only [Δ, j', m', Fm.shift, Syn.shift, subst_lt] using hj.shift.wk.wk
      have sumSucc : Δ ⊢[PRAAx]
          choleskySum H' m' (succ t') i' j' ≐
            add (choleskySum H' m' t' i' j') (choleskyTerm H' m' i' j' t') :=
        (RationalFiniteSum.sum_succ choleskyTermBody t' (choleskyData H' m' i' j')).eqTrans
          (add_congr (.eqRefl _) (cholesky_term_at H' m' i' j' t'))
      have resSucc : Δ ⊢[PRAAx]
          cell (residual H' m' (succ t')) i' j' ≐
            subtract (cell (residual H' m' t') i' j')
              (divide (multiply (cell (residual H' m' t') t' i') (cell (residual H' m' t') t' j'))
                (pivot H' m' t')) :=
        (cell_congr (residual_succ H' m' t') (.eqRefl _) (.eqRefl _)).eqTrans
          (schur_step_cell (residual H' m' t') m' t' i' j' hi' hj')
      have termEq := cholesky_term_schur H' m' i' j' t' hPos' hi' hj' htLt
      let S := choleskySum H' m' t' i' j'
      let A := cell (residual H' m' t') i' j'
      let B := divide (multiply (cell (residual H' m' t') t' i') (cell (residual H' m' t') t' j'))
        (pivot H' m' t')
      have stepSum : Δ ⊢[PRAAx]
          add (choleskySum H' m' (succ t') i' j') (cell (residual H' m' (succ t')) i' j') ≐
            add (add S (choleskyTerm H' m' i' j' t')) (subtract A B) :=
        add_congr sumSucc resSucc
      have stepAssoc : Δ ⊢[PRAAx]
          add (add S (choleskyTerm H' m' i' j' t')) (subtract A B) ≐
            add S (add B (subtract A B)) :=
        (add_associative S (choleskyTerm H' m' i' j' t') (subtract A B)).eqTrans
          (add_rationalEq_congr (rationalEq_refl S)
            (rationalEq_of_eq (add_rationalEq_congr termEq (rationalEq_refl (subtract A B)))))
      have cancelRight : Δ ⊢[PRAAx]
          add S (add B (subtract A B)) ≐ add S A :=
        add_rationalEq_congr (rationalEq_refl S)
          (rationalEq_trans (rationalEq_of_eq (add_subtract_cancel_left B A)) (rationalEq_recode A))
      exact rationalEq_trans (rationalEq_of_eq ((stepSum.eqTrans stepAssoc).eqTrans cancelRight)) ih
  have hit := by
    ipra_simpa_inst [Fm.subst_imp, subst_le, subst_rationalEq, subst_add, subst_choleskySum,
      subst_cell, subst_residual] using all.allE t
  exact hit.impE ht

/-- Full Cholesky sum identity: `∑_{k < m} w_k * L_{k, i} * L_{k, j} = H_{i, j}` (`i, j < m`). -/
theorem cholesky_sum_identity (H m i j : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (choleskySum H m m i j) (cell H i j) := by
  have tele := cholesky_telescoping H m m i j hPos hi hj (le_refl m)
  have zEnd := residual_final_zero H m i j hSym (positive_pivots_nonzero H m hPos) hi hj
  have drop0 : Γ ⊢[PRAAx]
      add (choleskySum H m m i j) (cell (residual H m m) i j) ≐ recode (choleskySum H m m i j) :=
    (add_rationalEq_congr (rationalEq_refl _) zEnd).eqTrans (add_zero_right _)
  exact rationalEq_trans (rationalEq_symm (rationalEq_trans (rationalEq_of_eq drop0) (rationalEq_recode _))) tele

/-! ## Cellwise bridge to `certified` and `weightedGram` -/

private theorem weight_list_lookup (w : PTm 2) (m x k : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] embed (entry (weightList w m x) k) ≐ naturalPoint (inst2 w k x) := by
  have e := weight_entry w m x k hk
  rw [weight_at] at e
  exact e

private theorem embed_left_metric_cell (w : PTm 2) (L m x i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    let P := RationalMatrixProductDeterminant.product (transpose L m m) (metric w m x) m
    Γ ⊢[PRAAx] embed (cell P i k) ≐
      qmul (naturalPoint (inst2 w k x)) (point (cell (matrix L m m) k i)) := by
  intro P
  let A := matrix L m m
  let q := qmul (naturalPoint (inst2 w k x)) (point (cell A k i))
  have hP := (product_cell_embedding (transpose L m m) (metric w m x) m i k hi hk).eqTrans
    (product_lookup (matrix (transpose L m m) m m) (matrix (metric w m x) m m) m i k hi hk)
  refine hP.eqTrans (Prf.eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
    ((spike_sum k q m (qmul_canonical _ _)).eqTrans (active_on k q m hk)))
  ipra_enter [hr] with [hi' := hi, hk' := hk]
    using [subst_scalarData, subst_matrix, subst_transpose, subst_metric]
  let m' := Syn.shift m
  let L' := Syn.shift L
  let x' := Syn.shift x
  let i' := Syn.shift i
  let k' := Syn.shift k
  let r' : PTm (n + 1) := var 0
  let Δ := lt r' m' :: Γ.map Fm.shift
  let A' := matrix L' m' m'
  let S' := weightList w m' x'
  let q' := qmul (naturalPoint (inst2 w k' x')) (point (cell A' k' i'))
  have hqShift : Syn.shift q = q' := by
    simp only [q, q', A, A', L', m', x', i', k', Syn.shift, subst_qmul, subst_naturalPoint,
      subst_inst2, subst_point, subst_cell, subst_matrix]
  have hScalar := scalar_body_at (Γ := Δ)
    (matrix (transpose L' m' m') m' m') (matrix (metric w m' x') m' m') i' k' r'
  have hLri := (matrix_lookup (transpose L' m' m') m' m' i' r' hi' hr).eqTrans
    (embed_congr (transpose_lookup L' m' m' i' r' hi' hr))
  have hDrk := (matrix_lookup (metric w m' x') m' m' r' k' hr hk').eqTrans
    (embed_congr (diagonal_cell S' m' r' k' hr hk'))
  have hRhs : Δ ⊢[PRAAx]
      inst2 spikeBody r' (spikeData k' (Syn.shift q)) ≐ spike k' q' r' := by
    rw [hqShift]
    exact spike_body_at k' q' r'
  refine hScalar.eqTrans (Prf.eqTrans ?_ hRhs.eqSymm)
  refine .orE (eq_or_ne r' k') ?_ ?_
  · have hEq : ((r' ≐ k') :: Δ) ⊢[PRAAx] r' ≐ k' := Prf.hyp0
    have hL : ((r' ≐ k') :: Δ) ⊢[PRAAx]
        cell (matrix (transpose L' m' m') m' m') i' r' ≐ embed (cell L' k' i') :=
      hLri.wk.eqTrans (embed_congr (cell_congr (.eqRefl _) hEq (.eqRefl _)))
    have hHitDiag : ((r' ≐ k') :: Δ) ⊢[PRAAx] diagonalEntry S' r' k' ≐ entry S' k' :=
      (RationalArithmetic.select_one _ _ _ (eqb_of_eq hEq)).eqTrans
        (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (.eqRefl _) hEq)
    have hW : ((r' ≐ k') :: Δ) ⊢[PRAAx]
        cell (matrix (metric w m' x') m' m') r' k' ≐ naturalPoint (inst2 w k' x') :=
      hDrk.wk.eqTrans ((embed_congr hHitDiag).eqTrans (weight_list_lookup w m' x' k' hk'.wk))
    have hPt : ((r' ≐ k') :: Δ) ⊢[PRAAx] embed (cell L' k' i') ≐ point (cell A' k' i') :=
      (point_embed (cell L' k' i')).eqSymm.eqTrans
        (point_congr (matrix_lookup L' m' m' k' i' hk'.wk hi'.wk).eqSymm)
    exact (qmul_congr (hL.eqTrans hPt) hW).eqTrans
      ((qmul_commutative _ _).eqTrans (spike_hit k' q' r' hEq).eqSymm)
  · have hNe : (neg (r' ≐ k') :: Δ) ⊢[PRAAx] neg (r' ≐ k') := Prf.hyp0
    have hMissDiag : (neg (r' ≐ k') :: Δ) ⊢[PRAAx] diagonalEntry S' r' k' ≐ scalarZero :=
      RationalArithmetic.select_zero _ _ _ (eqb_of_ne hNe)
    have hZero : (neg (r' ≐ k') :: Δ) ⊢[PRAAx]
        cell (matrix (metric w m' x') m' m') r' k' ≐ qzero :=
      hDrk.wk.eqTrans ((embed_congr hMissDiag).eqTrans embed_zero)
    exact (qmul_congr (.eqRefl _) hZero).eqTrans
      ((qmul_zero_right _).eqTrans (spike_miss k' q' r' hNe).eqSymm)

/-- Cellwise Gaussian identification: `(certified w L m x)_{i, j}` embeds literally to the
weighted Gram cell `(weightedGram w (matrix L m m) m m x)_{i, j}` (`i, j < m`). -/
theorem certified_cell_eq_weighted_gram (w : PTm 2) (L m x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (certified w L m x) i j) ≐
      cell (weightedGram w (matrix L m m) m m x) i j := by
  let P := RationalMatrixProductDeterminant.product (transpose L m m) (metric w m x) m
  let A := matrix L m m
  let W := weightedAdjoint w A m m x
  have hCert : Γ ⊢[PRAAx]
      embed (cell (certified w L m x) i j) ≐ scalarDot (matrix P m m) A m i j := by
    have eqC : certified w L m x = RationalMatrixProductDeterminant.product P L m := by
      simp [certified, RationalDeterminantGramMatrix.gramMatrix, P]
    rw [eqC]
    exact (product_cell_embedding P L m i j hi hj).eqTrans
      (product_lookup (matrix P m m) A m i j hi hj)
  have hWG : Γ ⊢[PRAAx]
      cell (weightedGram w A m m x) i j ≐ scalarDot W A m i j :=
    GaussianRationalRightMapRank.right_map_cell W A m m m i j hi hj
  refine hCert.eqTrans (Prf.eqTrans ?_ hWG.eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ m _ _ ?_
  ipra_enter [hk] with [hi' := hi] using [subst_scalarData]
  let m' := Syn.shift m
  let L' := Syn.shift L
  let x' := Syn.shift x
  let i' := Syn.shift i
  let j' := Syn.shift j
  let k' : PTm (n + 1) := var 0
  let P' := RationalMatrixProductDeterminant.product (transpose L' m' m') (metric w m' x') m'
  let A' := matrix L' m' m'
  let W' := weightedAdjoint w A' m' m' x'
  have hPS : Syn.shift P = P' := by
    simp only [P, P', L', m', x', Syn.shift, subst_product, subst_transpose, subst_metric]
  have hAS : Syn.shift A = A' := by
    simp only [A, A', L', m', Syn.shift, subst_matrix]
  have hWS : Syn.shift W = W' := by
    simp only [W, W', A, A', L', m', x', Syn.shift, subst_weightedAdjoint, subst_matrix]
  dsimp only [Syn.shift] at hPS hAS hWS
  rw [hPS, hAS, hWS]
  have hL := (matrix_lookup P' m' m' i' k' hi' hk).eqTrans
    ((embed_left_metric_cell w L' m' x' i' k' hi' hk).eqTrans
      (weighted_adjoint_at w A' m' m' x' hi' hk).eqSymm)
  exact (scalar_body_at (matrix P' m' m') A' i' j' k').eqTrans
    ((qmul_congr hL (.eqRefl _)).eqTrans (scalar_body_at W' A' i' j' k').eqSymm)

/-! ## Certificate and nonsingularity for arbitrary positive-pivot symmetric matrices -/

/-- Main constructive factorization theorem: any symmetric `m × m` rational matrix `H` with
positive Schur-complement pivots satisfies `sameCells H (certified pivotWeight (scaledFactor H m) m (pairT H m)) m`. -/
theorem symmetric_positive_certificate (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] sameCells H (certified pivotWeight (scaledFactor H m) m (pairT H m)) m := by
  unfold sameCells sameRow
  ipra_enter [hi, hj] with [hSym' := hSym, hPos' := hPos]
    using [subst_symmetric, subst_positivePivots, subst_rationalEq, subst_cell, subst_certified,
      subst_scaledFactor, subst_pairT]
  let H' := Syn.shift (Syn.shift H)
  let m' := Syn.shift (Syn.shift m)
  let i' : PTm (n + 2) := var 1
  let j' : PTm (n + 2) := var 0
  let L' := scaledFactor H' m'
  let x' := pairT H' m'
  let A' := matrix L' m' m'
  let W' := weightedAdjoint pivotWeight A' m' m' x'
  let Δ := lt j' m' :: lt i' m' :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hCert := certified_cell_eq_weighted_gram pivotWeight L' m' x' i' j' hi hj
  have hGram := GaussianRationalRightMapRank.right_map_cell W' A' m' m' m' i' j' hi hj
  have hCholEmbed : Δ ⊢[PRAAx] embed (choleskySum H' m' m' i' j') ≐ scalarDot W' A' m' i' j' := by
    refine (RationalGaussianRealPart.embed_sum choleskyTermBody m' (choleskyData H' m' i' j')).eqTrans ?_
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ m' _ _ ?_
    ipra_enter [hk] using [RationalGaussianRealPart.embedBody, subst_scalarData]
    let H₂ := Syn.shift H'
    let m₂ := Syn.shift m'
    let i₂ := Syn.shift i'
    let j₂ := Syn.shift j'
    let k₂ : PTm (n + 3) := var 0
    let Δ₂ := lt k₂ m₂ :: List.map Fm.shift Δ
    let L₂ := scaledFactor H₂ m₂
    let x₂ := pairT H₂ m₂
    let A₂ := matrix L₂ m₂ m₂
    let W₂ := weightedAdjoint pivotWeight A₂ m₂ m₂ x₂
    have hi₂ : Δ₂ ⊢[PRAAx] lt i₂ m₂ := by
      simpa only [Δ₂, Δ, i₂, m₂, i', j', m', Fm.shift, Syn.shift, subst_lt] using hi.shift.wk
    have hj₂ : Δ₂ ⊢[PRAAx] lt j₂ m₂ := by
      simpa only [Δ₂, Δ, j₂, m₂, i', j', m', Fm.shift, Syn.shift, subst_lt] using hj.shift.wk
    have hWS₂ : Syn.shift W' = W₂ := by
      simp only [W', W₂, A', A₂, L', L₂, H₂, m₂, x', x₂, Syn.shift, subst_weightedAdjoint,
        subst_matrix, subst_scaledFactor, subst_pairT]
    have hAS₂ : Syn.shift A' = A₂ := by
      simp only [A', A₂, L', L₂, H₂, m₂, Syn.shift, subst_matrix, subst_scaledFactor]
    dsimp only [Syn.shift] at hWS₂ hAS₂
    rw [hWS₂, hAS₂]
    have lhsAt : Δ₂ ⊢[PRAAx]
        inst2 (RationalGaussianRealPart.embedBody choleskyTermBody) k₂ (choleskyData H₂ m₂ i₂ j₂) ≐
          qmul (qmul (embed (natCode (inst2 pivotWeight k₂ x₂))) (embed (cell L₂ k₂ i₂)))
            (embed (cell L₂ k₂ j₂)) := by
      have eqB : inst2 (RationalGaussianRealPart.embedBody choleskyTermBody) k₂ (choleskyData H₂ m₂ i₂ j₂) =
          embed (RationalFiniteSum.term choleskyTermBody k₂ (choleskyData H₂ m₂ i₂ j₂)) := by
        simp [RationalGaussianRealPart.embedBody, RationalFiniteSum.term, inst2, subst_embed]
      rw [eqB]
      refine (embed_congr (cholesky_term_at H₂ m₂ i₂ j₂ k₂)).eqTrans ?_
      unfold choleskyTerm
      exact (embed_multiply _ _).eqTrans (qmul_congr (embed_multiply _ _) (.eqRefl _))
    have wEq := (natural_point_embed (Γ := Δ₂) (inst2 pivotWeight k₂ x₂)).eqSymm
    have l1Eq : Δ₂ ⊢[PRAAx] embed (cell L₂ k₂ i₂) ≐ point (cell A₂ k₂ i₂) :=
      (point_embed (cell L₂ k₂ i₂)).eqSymm.eqTrans
        (point_congr (matrix_lookup L₂ m₂ m₂ k₂ i₂ hk hi₂).eqSymm)
    have l2Eq : Δ₂ ⊢[PRAAx] embed (cell L₂ k₂ j₂) ≐ cell A₂ k₂ j₂ :=
      (matrix_lookup L₂ m₂ m₂ k₂ j₂ hk hj₂).eqSymm
    have rhsAt : Δ₂ ⊢[PRAAx]
        qmul (qmul (naturalPoint (inst2 pivotWeight k₂ x₂)) (point (cell A₂ k₂ i₂))) (cell A₂ k₂ j₂) ≐
          inst2 scalarBody k₂ (scalarData W₂ A₂ i₂ j₂) :=
      (qmul_congr (weighted_adjoint_at pivotWeight A₂ m₂ m₂ x₂ hi₂ hk).eqSymm (.eqRefl _)).eqTrans
        (scalar_body_at W₂ A₂ i₂ j₂ k₂).eqSymm
    exact lhsAt.eqTrans ((qmul_congr (qmul_congr wEq l1Eq) l2Eq).eqTrans rhsAt)
  have hRatCert : Δ ⊢[PRAAx]
      rationalEq (choleskySum H' m' m' i' j') (cell (certified pivotWeight L' m' x') i' j') :=
    (embed_eq_iff _ _).iffMp (hCholEmbed.eqTrans (hCert.eqTrans hGram).eqSymm)
  exact rationalEq_trans (rationalEq_symm (cholesky_sum_identity H' m' i' j' hSym' hPos' hi hj)) hRatCert

/-- Any symmetric `m × m` rational matrix with positive Schur pivots is nonsingular. -/
theorem symmetric_positive_nonzero (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] nonzero (determinant H m) :=
  factored_nonzero pivotWeight H (scaledFactor H m) m (pairT H m)
    (symmetric_positive_certificate H m hSym hPos)
    (positive_pivots_weights H m hPos)
    (positive_pivots_factor_nonzero H m hSym hPos)

#print axioms symmetric_at
#print axioms residual_symmetric
#print axioms residual_row_zero_norm
#print axioms residual_zero_row
#print axioms residual_zero_col
#print axioms residual_final_zero
#print axioms unit_factor_upper_triangular
#print axioms unit_factor_unit_diagonal
#print axioms unit_factor_nonzero_diagonal
#print axioms positive_pivots_weights
#print axioms positive_pivots_factor_nonzero
#print axioms cholesky_telescoping
#print axioms cholesky_sum_identity
#print axioms certified_cell_eq_weighted_gram
#print axioms symmetric_positive_certificate
#print axioms symmetric_positive_nonzero

end LeanProofs.IPRA.Analysis.RationalSymmetricFactorization
