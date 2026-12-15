import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSymmetricFactorization
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramColumnBound

/-! # Positive-definite symmetric Hadamard inequalities and determinant ceilings

Combines the Schur-complement Cholesky certificate from `RationalSymmetricFactorization`
with the per-column Gram Hadamard pipeline from `RationalGramColumnBound` to obtain
rational Hadamard inequalities, Gram determinant bounds, and denominator-cleared integer
ceilings directly from symmetry (`symmetric H m`) and positive pivots (`positivePivots H m`)
along with bounds on matrix diagonal entries.

All public `symmetric_positive_*` theorems hold unconditionally for all `m` (`m = 0` as well
as `m ≥ 1`). -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalPositiveDefiniteHadamard

open_ipra
open GaussianPositiveRealArithmetic (sign)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (product_lookup scalarBody scalarData scalarDot scalar_body_at
  subst_scalarData)
open GaussianRationalMetric (bounded)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode)
open GaussianScalarDeterminant (scalarDet)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramChange (adjoint adjoint_at
  subst_adjoint weighted_gram_right_map_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramDiagonal (diagonalValue
  diagonal_value_nonnegative weighted_gram_diagonal_value)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamardReal
  (weighted_gram_real_nonnegative)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotOrder (determinantValue)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedGram (weightedGram subst_weightedGram)
open RationalArgmin (eq_le rationalEq rationalEq_congr rationalLE rationalLE_congr reflexive
  subst_rationalEq subst_rationalLE transitive)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value subst_gramMatrix)
open RationalDivision (rationalEq_trans)
open RationalEmbeddedBound (cross_bound)
open RationalGaussianEmbedding (embed embed_eq_iff scalarOne)
open RationalGaussianRealPart (embed_congr)
open RationalGramCertificate (cell_at factored_frame sameCells subst_sameCells)
open RationalGramColumnBound (factored_column_hadamard fraction_product_bounded natProd natProd_pos
  positiveDens ratioBody)
open RationalGramDiagonal (certified subst_certified)
open RationalGramFrame (framed subst_framed)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalMatrixProductDeterminant (product_cell_embedding)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant empty_determinant product_zero)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalSymmetricFactorization (certified_cell_eq_weighted_gram pivotWeight positivePivots
  scaledFactor symmetric symmetric_positive_certificate symmetric_positive_nonzero)
open RationalTriangularDeterminant (diagCellBody)
open RowGramColumnHadamard (columnCaps column_weighted_gram_hadamard nonnegCaps)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem rationalLE_of_rationalEq_left {a a' b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a a') (hb : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE a' b :=
  transitive (eq_le ha.eqSymm) hb

private theorem rationalLE_of_rationalEq_right {a b b' : PTm n}
    (hb : Γ ⊢[PRAAx] rationalEq b b') (ha : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE a b' :=
  transitive ha (eq_le hb)

private theorem zero_le_one_rational : Γ ⊢[PRAAx] rationalLE (natCode zero) scalarOne := by
  have h0 : Γ ⊢[PRAAx] RationalArithmetic.represents (natCode zero) (ZT.ofNat zero) one :=
    normalize_preserves_value (ZT.ofNat zero) one (le_refl one)
  have h1 : Γ ⊢[PRAAx] RationalArithmetic.represents scalarOne (ZT.ofNat one) one :=
    normalize_preserves_value (ZT.ofNat one) one (le_refl one)
  have h01 : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat one) :=
    le_congr (add_zero zero).eqSymm (add_zero one).eqSymm (zero_le one)
  have hle : Γ ⊢[PRAAx] zle (ZT.ofNat zero * ZT.ofNat one) (ZT.ofNat one * ZT.ofNat one) := by
    ipra_zle 1*zsl h01
  exact RationalArithmetic.order_of_representations (natCode zero) scalarOne
    (ZT.ofNat zero) (ZT.ofNat one) one one h0 h1 (le_refl one) (le_refl one) hle

private theorem sign_of_nonneg {a : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (natCode zero) a) :
    Γ ⊢[PRAAx] sign a := by
  have h0 : Γ ⊢[PRAAx] RationalArithmetic.represents (natCode zero) (ZT.ofNat zero) one :=
    normalize_preserves_value (ZT.ofNat zero) one (le_refl one)
  have hSign0 : Γ ⊢[PRAAx] sign (natCode zero) :=
    GaussianRationalL1.nonnegative_of_representation (natCode zero) zero one (le_refl one) h0
  exact GaussianRationalL1.nonnegative_of_lower (natCode zero) a hSign0 h

private theorem scalar_dot_ext {A A' B B' m r j : PTm n}
    (hA : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      cell (Syn.shift A) (Syn.shift r) (var 0) ≐ cell (Syn.shift A') (Syn.shift r) (var 0)))
    (hB : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      cell (Syn.shift B) (var 0) (Syn.shift j) ≐ cell (Syn.shift B') (var 0) (Syn.shift j))) :
    Γ ⊢[PRAAx] scalarDot A B m r j ≐ scalarDot A' B' m r j := by
  have hT : Γ ⊢[PRAAx] termsEqual scalarBody scalarBody m (scalarData A B r j) (scalarData A' B' r j) := by
    unfold termsEqual
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have hk : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
    have hAk := hA.allOpen.wk.impE hk
    have hBk := hB.allOpen.wk.impE hk
    have sL : Δ ⊢[PRAAx] inst2 scalarBody (var 0) (Syn.shift (scalarData A B r j)) ≐
        qmul (cell (Syn.shift A) (Syn.shift r) (var 0)) (cell (Syn.shift B) (var 0) (Syn.shift j)) := by
      simpa only [Syn.shift, subst_scalarData] using
        scalar_body_at (Γ := Δ) (Syn.shift A) (Syn.shift B) (Syn.shift r) (Syn.shift j) (var 0)
    have sR : Δ ⊢[PRAAx] inst2 scalarBody (var 0) (Syn.shift (scalarData A' B' r j)) ≐
        qmul (cell (Syn.shift A') (Syn.shift r) (var 0)) (cell (Syn.shift B') (var 0) (Syn.shift j)) := by
      simpa only [Syn.shift, subst_scalarData] using
        scalar_body_at (Γ := Δ) (Syn.shift A') (Syn.shift B') (Syn.shift r) (Syn.shift j) (var 0)
    have mulEq : Δ ⊢[PRAAx]
        qmul (cell (Syn.shift A) (Syn.shift r) (var 0)) (cell (Syn.shift B) (var 0) (Syn.shift j)) ≐
        qmul (cell (Syn.shift A') (Syn.shift r) (var 0)) (cell (Syn.shift B') (var 0) (Syn.shift j)) := by
      ipra_congr (qmul (var 0) (var 1) : PTm 2) with [hAk, hBk]
    exact sL.eqTrans (mulEq.eqTrans sR.eqSymm)
  exact GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody m
    (scalarData A B r j) (scalarData A' B' r j) hT

/-! ## Cellwise and diagonal identities for factored Gram matrices -/

/-- Each cell `(i, j)` (`i, j < m`) of a factored Gram matrix `Yᵀ H Y` (with
`sameCells H (certified w L m x) m`) embeds to the corresponding cell of the weighted Gram matrix
of the framed matrix `framed (matrix L m m) Y m m = L Y`. -/
theorem factored_gram_cell_eq_weighted_gram (w : PTm 2) (H L Y m x i j : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (gramMatrix H Y m) i j) ≐
      cell (weightedGram w (framed (matrix L m m) Y m m) m m x) i j := by
  let T := transpose Y m m
  let P₁ := RationalMatrixProductDeterminant.product T H m
  let A_adj := adjoint (matrix Y m m) m m
  let W := weightedGram w (matrix L m m) m m x
  let MY := matrix Y m m
  have hStep1 := (product_cell_embedding P₁ Y m i j hi hj).eqTrans
    (product_lookup (matrix P₁ m m) MY m i j hi hj)
  have hRowEq : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      cell (Syn.shift (matrix P₁ m m)) (Syn.shift i) (var 0) ≐
      cell (Syn.shift (rightMap A_adj W m m m)) (Syn.shift i) (var 0)) := by
    refine .allI (.impI ?_)
    let Δ₁ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have hk : Δ₁ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
    have hi₁ : Δ₁ ⊢[PRAAx] lt (Syn.shift i) (Syn.shift m) := by
      simpa only [Fm.shift, Syn.shift, subst_lt] using hi.shift.wk
    have hCert₁ : Δ₁ ⊢[PRAAx] sameCells (Syn.shift H)
        (certified w (Syn.shift L) (Syn.shift m) (Syn.shift x)) (Syn.shift m) := by
      simpa only [Fm.shift, Syn.shift, subst_sameCells, subst_certified] using cert.shift.wk
    have lk1 := RationalRowSpanGaussianEmbedding.matrix_lookup
      (Syn.shift P₁) (Syn.shift m) (Syn.shift m) (Syn.shift i) (var 0) hi₁ hk
    have p1Emb := product_cell_embedding (Syn.shift T) (Syn.shift H) (Syn.shift m) (Syn.shift i) (var 0) hi₁ hk
    have p1Dot := product_lookup (matrix (Syn.shift T) (Syn.shift m) (Syn.shift m))
      (matrix (Syn.shift H) (Syn.shift m) (Syn.shift m)) (Syn.shift m) (Syn.shift i) (var 0) hi₁ hk
    have hLeft : Δ₁ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        cell (Syn.shift (matrix (Syn.shift T) (Syn.shift m) (Syn.shift m))) (Syn.shift (Syn.shift i)) (var 0) ≐
        cell (Syn.shift (Syn.shift A_adj)) (Syn.shift (Syn.shift i)) (var 0)) := by
      refine .allI (.impI ?_)
      let Δ₂ := lt (var 0) (Syn.shift (Syn.shift m)) :: Δ₁.map Fm.shift
      have hr : Δ₂ ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift m)) := Prf.hyp0
      have hi₂ : Δ₂ ⊢[PRAAx] lt (Syn.shift (Syn.shift i)) (Syn.shift (Syn.shift m)) := by
        simpa only [Fm.shift, Syn.shift, subst_lt] using hi₁.shift.wk
      let m₂ := Syn.shift (Syn.shift m)
      let Y₂ := Syn.shift (Syn.shift Y)
      let i₂ := Syn.shift (Syn.shift i)
      let r₂ : PTm (n + 2) := var 0
      have lT := RationalRowSpanGaussianEmbedding.matrix_lookup
        (transpose Y₂ m₂ m₂) m₂ m₂ i₂ r₂ hi₂ hr
      have trEq := embed_congr (transpose_lookup Y₂ m₂ m₂ i₂ r₂ hi₂ hr)
      have ptEq := (point_embed (Γ := Δ₂) (cell Y₂ r₂ i₂)).eqSymm
      have lY := point_congr (RationalRowSpanGaussianEmbedding.matrix_lookup Y₂ m₂ m₂ r₂ i₂ hr hi₂).eqSymm
      have adjEq := (adjoint_at (matrix Y₂ m₂ m₂) m₂ m₂ i₂ r₂ hi₂ hr).eqSymm
      have chain := lT.eqTrans (trEq.eqTrans (ptEq.eqTrans (lY.eqTrans adjEq)))
      simpa only [Δ₂, T, A_adj, m₂, Y₂, i₂, r₂, Syn.shift, subst_matrix, subst_transpose, subst_adjoint] using chain
    have hRight : Δ₁ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        cell (Syn.shift (matrix (Syn.shift H) (Syn.shift m) (Syn.shift m))) (var 0) (Syn.shift (var 0)) ≐
        cell (Syn.shift (Syn.shift W)) (var 0) (Syn.shift (var 0))) := by
      refine .allI (.impI ?_)
      let Δ₂ := lt (var 0) (Syn.shift (Syn.shift m)) :: Δ₁.map Fm.shift
      have hr : Δ₂ ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift m)) := Prf.hyp0
      have hk₂ : Δ₂ ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift (Syn.shift m)) := by
        simpa only [Fm.shift, Syn.shift, subst_lt] using hk.shift.wk
      have hCert₂ : Δ₂ ⊢[PRAAx] sameCells (Syn.shift (Syn.shift H))
          (certified w (Syn.shift (Syn.shift L)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift x)))
          (Syn.shift (Syn.shift m)) := by
        simpa only [Fm.shift, Syn.shift, subst_sameCells, subst_certified] using hCert₁.shift.wk
      let m₂ := Syn.shift (Syn.shift m)
      let H₂ := Syn.shift (Syn.shift H)
      let L₂ := Syn.shift (Syn.shift L)
      let x₂ := Syn.shift (Syn.shift x)
      let r₂ : PTm (n + 2) := var 0
      let k₂ : PTm (n + 2) := Syn.shift (var 0)
      have lH := RationalRowSpanGaussianEmbedding.matrix_lookup H₂ m₂ m₂ r₂ k₂ hr hk₂
      have cH := (embed_eq_iff (cell H₂ r₂ k₂) (cell (certified w L₂ m₂ x₂) r₂ k₂)).iffMpr
        (cell_at H₂ (certified w L₂ m₂ x₂) m₂ r₂ k₂ hCert₂ hr hk₂)
      have wgEq := certified_cell_eq_weighted_gram w L₂ m₂ x₂ r₂ k₂ hr hk₂
      have chain := lH.eqTrans (cH.eqTrans wgEq)
      simpa only [Δ₂, W, m₂, H₂, L₂, x₂, r₂, k₂, Syn.shift, subst_matrix, subst_weightedGram] using chain
    have dotEq := scalar_dot_ext hLeft hRight
    have rmEq := (right_map_cell (Syn.shift A_adj) (Syn.shift W) (Syn.shift m) (Syn.shift m) (Syn.shift m)
      (Syn.shift i) (var 0) hi₁ hk).eqSymm
    have chain := lk1.eqTrans (by
      simpa only [P₁, Syn.shift, RationalMatrixProductDeterminant.subst_product] using
        p1Emb.eqTrans (p1Dot.eqTrans (dotEq.eqTrans rmEq)))
    simpa only [Δ₁, Fm.shift, Syn.shift, subst_matrix, subst_rightMap] using chain
  have hColEq : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      cell (Syn.shift MY) (var 0) (Syn.shift j) ≐ cell (Syn.shift MY) (var 0) (Syn.shift j)) :=
    .allI (.impI (.eqRefl _))
  have hOuter := scalar_dot_ext hRowEq hColEq
  have hRmLeft := (right_map_cell (rightMap A_adj W m m m) MY m m m i j hi hj).eqSymm
  have hAssoc := right_map_assoc_at A_adj W MY m m m m i j hi hj
  have hWg := (weighted_gram_right_map_at w (matrix L m m) MY m m m x i j hi hj).eqSymm
  exact hStep1.eqTrans (hOuter.eqTrans (hRmLeft.eqTrans (hAssoc.eqTrans hWg)))

/-- Each diagonal entry `i < m` of `gramMatrix H Y m` has the same rational value as
`diagonalValue w (framed (matrix L m m) Y m m) m x i`. -/
theorem factored_gram_diagonal_eq (w : PTm 2) (H L Y m x i : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalEq (cell (gramMatrix H Y m) i i)
      (diagonalValue w (framed (matrix L m m) Y m m) m x i) := by
  have e1 := factored_gram_cell_eq_weighted_gram w H L Y m x i i cert hi hi
  have e2 := weighted_gram_diagonal_value w (framed (matrix L m m) Y m m) m m x i hi
  exact (embed_eq_iff _ _).iffMp (e1.eqTrans e2)

/-- Each diagonal entry `i < m` of a certified matrix `H` has the same rational value as
`diagonalValue w (matrix L m m) m x i`. -/
theorem factored_self_diagonal_eq (w : PTm 2) (H L m x i : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalEq (cell H i i) (diagonalValue w (matrix L m m) m x i) := by
  have hCert := (embed_eq_iff _ _).iffMpr (cell_at H (certified w L m x) m i i cert hi hi)
  have hWg := certified_cell_eq_weighted_gram w L m x i i hi hi
  have hDiag := weighted_gram_diagonal_value w (matrix L m m) m m x i hi
  exact (embed_eq_iff _ _).iffMp (hCert.eqTrans (hWg.eqTrans hDiag))

/-! ## Diagonal caps on matrix entries and transfer to weighted-Gram column caps -/

/-- Every diagonal entry `cell M i i` (`i < m`) of a rational matrix `M` is bounded above by
the cap `inst2 c i y`. -/
def gramDiagonalCaps (c : PTm 2) (M m y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    rationalLE (cell (Syn.shift M) (var 0) (var 0)) (inst2 c (var 0) (Syn.shift y)))

ipra_subst gramDiagonalCaps [subst_rationalLE, subst_cell, subst_inst2, Syn.subst_shift, Syn.shift_subst]

theorem gram_diagonal_cap_at (c : PTm 2) (M m y i : PTm n)
    (h : Γ ⊢[PRAAx] gramDiagonalCaps c M m y) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (cell M i i) (inst2 c i y) := by
  ipra_elim h at i with [hi] using [gramDiagonalCaps, subst_rationalLE, subst_cell, subst_inst2,
    Syn.subst_shift, Syn.shift_subst]

/-- Every matrix `M` satisfies `gramDiagonalCaps diagCellBody M m M`. -/
theorem gram_diagonal_caps_self (M m : PTm n) :
    Γ ⊢[PRAAx] gramDiagonalCaps diagCellBody M m M := by
  unfold gramDiagonalCaps
  refine .allI (.impI ?_)
  have hInst : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx]
      inst2 diagCellBody (var 0) (Syn.shift M) ≐ cell (Syn.shift M) (var 0) (var 0) := by
    simp only [diagCellBody, inst2, subst_cell, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact .eqRefl _
  exact rationalLE_congr (.eqRefl _) hInst.eqSymm (reflexive _)

/-- Every diagonal entry `i < m` of `gramMatrix H Y m` (with a certificate for `H`) is
nonnegative both in `rationalLE (natCode zero)` and in `GaussianPositiveRealArithmetic.sign`. -/
theorem factored_gram_diagonal_nonneg (w : PTm 2) (H L Y m x i : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (cell (gramMatrix H Y m) i i) ⋏
      sign (cell (gramMatrix H Y m) i i) := by
  have hEq := factored_gram_diagonal_eq w H L Y m x i cert hi
  have hNN := diagonal_value_nonnegative (Γ := Γ) w (framed (matrix L m m) Y m m) m x i
  have hLe := rationalLE_of_rationalEq_right hEq.eqSymm hNN
  exact .andI hLe (sign_of_nonneg hLe)

/-- Every diagonal entry `i < m` of a certified matrix `H` is nonnegative both in
`rationalLE (natCode zero)` and in `GaussianPositiveRealArithmetic.sign`. -/
theorem factored_self_diagonal_nonneg (w : PTm 2) (H L m x i : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (cell H i i) ⋏ sign (cell H i i) := by
  have hEq := factored_self_diagonal_eq w H L m x i cert hi
  have hNN := diagonal_value_nonnegative (Γ := Γ) w (matrix L m m) m x i
  have hLe := rationalLE_of_rationalEq_right hEq.eqSymm hNN
  exact .andI hLe (sign_of_nonneg hLe)

/-- Matrix diagonal caps on `gramMatrix H Y m` transfer to `columnCaps` on the framed matrix
`framed (matrix L m m) Y m m`. -/
theorem factored_column_caps_of_gram_diagonal (w c : PTm 2) (H L Y m x y : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps c (gramMatrix H Y m) m y) :
    Γ ⊢[PRAAx] columnCaps w c (framed (matrix L m m) Y m m) m m x y := by
  unfold columnCaps
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
  have hCert : Δ ⊢[PRAAx] sameCells (Syn.shift H)
      (certified w (Syn.shift L) (Syn.shift m) (Syn.shift x)) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_sameCells, subst_certified] using cert.shift.wk
  have hCaps' : Δ ⊢[PRAAx] gramDiagonalCaps c
      (gramMatrix (Syn.shift H) (Syn.shift Y) (Syn.shift m)) (Syn.shift m) (Syn.shift y) := by
    simpa only [Fm.shift, Syn.shift, subst_gramDiagonalCaps, subst_gramMatrix] using hCaps.shift.wk
  have hEq := factored_gram_diagonal_eq w (Syn.shift H) (Syn.shift L) (Syn.shift Y)
    (Syn.shift m) (Syn.shift x) (var 0) hCert hi
  have hCap := gram_diagonal_cap_at c (gramMatrix (Syn.shift H) (Syn.shift Y) (Syn.shift m))
    (Syn.shift m) (Syn.shift y) (var 0) hCaps' hi
  have hRes := rationalLE_of_rationalEq_left hEq hCap
  simpa only [Δ, Fm.shift, Syn.shift, subst_framed, subst_matrix] using hRes

/-- Matrix diagonal caps on `gramMatrix H Y m` (for a certified matrix `H`) automatically yield
`nonnegCaps c m y`. -/
theorem factored_gram_nonneg_caps_of_diagonal (w c : PTm 2) (H L Y m x y : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps c (gramMatrix H Y m) m y) :
    Γ ⊢[PRAAx] nonnegCaps c m y := by
  unfold nonnegCaps
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
  have hCert : Δ ⊢[PRAAx] sameCells (Syn.shift H)
      (certified w (Syn.shift L) (Syn.shift m) (Syn.shift x)) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_sameCells, subst_certified] using cert.shift.wk
  have hCaps' : Δ ⊢[PRAAx] gramDiagonalCaps c
      (gramMatrix (Syn.shift H) (Syn.shift Y) (Syn.shift m)) (Syn.shift m) (Syn.shift y) := by
    simpa only [Fm.shift, Syn.shift, subst_gramDiagonalCaps, subst_gramMatrix] using hCaps.shift.wk
  have hDiag := (factored_gram_diagonal_nonneg w (Syn.shift H) (Syn.shift L) (Syn.shift Y)
    (Syn.shift m) (Syn.shift x) (var 0) hCert hi).andE₁
  have hCap := gram_diagonal_cap_at c (gramMatrix (Syn.shift H) (Syn.shift Y) (Syn.shift m))
    (Syn.shift m) (Syn.shift y) (var 0) hCaps' hi
  exact sign_of_nonneg (transitive hDiag hCap)

/-- Matrix diagonal caps on a certified matrix `H` transfer to `columnCaps` on `matrix L m m`. -/
theorem factored_self_column_caps_of_diagonal (w c : PTm 2) (H L m x y : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps c H m y) :
    Γ ⊢[PRAAx] columnCaps w c (matrix L m m) m m x y := by
  unfold columnCaps
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
  have hCert : Δ ⊢[PRAAx] sameCells (Syn.shift H)
      (certified w (Syn.shift L) (Syn.shift m) (Syn.shift x)) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_sameCells, subst_certified] using cert.shift.wk
  have hCaps' : Δ ⊢[PRAAx] gramDiagonalCaps c (Syn.shift H) (Syn.shift m) (Syn.shift y) := by
    simpa only [Fm.shift, Syn.shift, subst_gramDiagonalCaps] using hCaps.shift.wk
  have hEq := factored_self_diagonal_eq w (Syn.shift H) (Syn.shift L) (Syn.shift m) (Syn.shift x) (var 0)
    hCert hi
  have hCap := gram_diagonal_cap_at c (Syn.shift H) (Syn.shift m) (Syn.shift y) (var 0) hCaps' hi
  have hRes := rationalLE_of_rationalEq_left hEq hCap
  simpa only [Δ, Fm.shift, Syn.shift, subst_matrix] using hRes

/-- Matrix diagonal caps on a certified matrix `H` automatically yield `nonnegCaps c m y`. -/
theorem factored_self_nonneg_caps_of_diagonal (w c : PTm 2) (H L m x y : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps c H m y) :
    Γ ⊢[PRAAx] nonnegCaps c m y := by
  unfold nonnegCaps
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
  have hCert : Δ ⊢[PRAAx] sameCells (Syn.shift H)
      (certified w (Syn.shift L) (Syn.shift m) (Syn.shift x)) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_sameCells, subst_certified] using cert.shift.wk
  have hCaps' : Δ ⊢[PRAAx] gramDiagonalCaps c (Syn.shift H) (Syn.shift m) (Syn.shift y) := by
    simpa only [Fm.shift, Syn.shift, subst_gramDiagonalCaps] using hCaps.shift.wk
  have hDiag := (factored_self_diagonal_nonneg w (Syn.shift H) (Syn.shift L) (Syn.shift m)
    (Syn.shift x) (var 0) hCert hi).andE₁
  have hCap := gram_diagonal_cap_at c (Syn.shift H) (Syn.shift m) (Syn.shift y) (var 0) hCaps' hi
  exact sign_of_nonneg (transitive hDiag hCap)

/-! ## Factored and positive-definite Hadamard bounds for all dimensions `m` -/

private theorem empty_det_eq_one (A m : PTm n) (hm : Γ ⊢[PRAAx] zero ≐ m) :
    Γ ⊢[PRAAx] rationalEq (determinant A m) scalarOne := by
  have hm0 : Γ ⊢[PRAAx] determinant A m ≐ determinant A zero := by
    ipra_congr (determinant (var 0) (var 1) : PTm 2) with [.eqRefl A, hm.eqSymm]
  exact rationalEq_congr hm0.eqSymm (.eqRefl _) (empty_determinant A)

private theorem empty_prod_eq_one (c : PTm 2) (m y : PTm n) (hm : Γ ⊢[PRAAx] zero ≐ m) :
    Γ ⊢[PRAAx] rationalEq (RationalScalarDeterminantGaussianEmbedding.product c m y) scalarOne := by
  have hm0 : Γ ⊢[PRAAx] RationalScalarDeterminantGaussianEmbedding.product c m y ≐
      RationalScalarDeterminantGaussianEmbedding.product c zero y := by
    ipra_congr (RationalScalarDeterminantGaussianEmbedding.product c (var 0) (var 1) : PTm 2)
      with [hm.eqSymm, .eqRefl y]
  exact rationalEq_trans (RationalDivision.rationalEq_of_eq hm0)
    (RationalDivision.rationalEq_of_eq (product_zero c y))

/-- Hadamard inequality directly for a certified matrix `H` (`0 ≤ det H ≤ ∏ c(i, y)`),
valid for all `m ≥ 0`. -/
theorem factored_self_column_hadamard (w c : PTm 2) (H L m x y : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w c (matrix L m m) m m x y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant H m) ⋏
      rationalLE (determinant H m) (RationalScalarDeterminantGaussianEmbedding.product c m y) := by
  refine .orE (lt_or_eq_of_le (zero_le m)) ?_ ?_
  · have hm : (lt zero m :: Γ) ⊢[PRAAx] le one m := Prf.hyp0
    have cert' : (lt zero m :: Γ) ⊢[PRAAx] sameCells H (certified w L m x) m := cert.wk
    have hF := factored_frame w H L m x cert'
    have hReal := weighted_gram_real_nonnegative w (matrix L m m) m m x hm
    have hEq := (embed_eq_iff (determinant H m) (determinantValue w (matrix L m m) m m x)).iffMp
      (hF.eqTrans hReal.andE₁)
    have hLo := rationalLE_of_rationalEq_right hEq.eqSymm hReal.andE₂
    have hNN' : (lt zero m :: Γ) ⊢[PRAAx] nonnegCaps c m y := hNN.wk
    have hCaps' : (lt zero m :: Γ) ⊢[PRAAx] columnCaps w c (matrix L m m) m m x y := hCaps.wk
    have hUp := column_weighted_gram_hadamard w c (matrix L m m) m m x y hNN' hCaps'
    exact .andI hLo (rationalLE_of_rationalEq_left hEq.eqSymm hUp)
  · have hm : ((zero ≐ m) :: Γ) ⊢[PRAAx] zero ≐ m := Prf.hyp0
    have hD := empty_det_eq_one H m hm
    have hP := empty_prod_eq_one c m y hm
    have hLo := rationalLE_of_rationalEq_right hD.eqSymm (zero_le_one_rational (Γ := (zero ≐ m) :: Γ))
    have hUp := rationalLE_of_rationalEq_right hP.eqSymm (eq_le hD)
    exact .andI hLo hUp

/-- Factored Gram Hadamard inequality (`0 ≤ det(Yᵀ H Y) ≤ ∏ c(i, y)`), valid for all `m ≥ 0`. -/
theorem factored_gram_column_hadamard (w c : PTm 2) (H L Y m x y : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w c (framed (matrix L m m) Y m m) m m x y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m)
        (RationalScalarDeterminantGaussianEmbedding.product c m y) := by
  refine .orE (lt_or_eq_of_le (zero_le m)) ?_ ?_
  · have hm : (lt zero m :: Γ) ⊢[PRAAx] le one m := Prf.hyp0
    exact factored_column_hadamard w c H L Y m x y hm cert.wk hNN.wk hCaps.wk
  · have hm : ((zero ≐ m) :: Γ) ⊢[PRAAx] zero ≐ m := Prf.hyp0
    have hD := empty_det_eq_one (gramMatrix H Y m) m hm
    have hP := empty_prod_eq_one c m y hm
    have hLo := rationalLE_of_rationalEq_right hD.eqSymm (zero_le_one_rational (Γ := (zero ≐ m) :: Γ))
    have hUp := rationalLE_of_rationalEq_right hP.eqSymm (eq_le hD)
    exact .andI hLo hUp

/-- Schur-complement certificate caps for a symmetric rational matrix with positive pivots:
all diagonal entries of `H` are nonnegative and bound the diagonal entries of the associated
weighted Gram representation `scaledFactor H m`. -/
theorem symmetric_positive_hadamard_caps (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx]
      nonnegCaps diagCellBody m H ⋏
      columnCaps pivotWeight diagCellBody (matrix (scaledFactor H m) m m) m m (pairT H m) H := by
  have cert := symmetric_positive_certificate H m hSym hPos
  have diagCaps := gram_diagonal_caps_self (Γ := Γ) H m
  exact .andI
    (factored_self_nonneg_caps_of_diagonal pivotWeight diagCellBody H (scaledFactor H m) m
      (pairT H m) H cert diagCaps)
    (factored_self_column_caps_of_diagonal pivotWeight diagCellBody H (scaledFactor H m) m
      (pairT H m) H cert diagCaps)

/-- Positive-definite Hadamard inequality with arbitrary matrix-diagonal caps `c`:
if `H` is symmetric with positive pivots and `H_{i, i} ≤ c(i, y)` for `i < m`, then
`0 ≤ det H ≤ ∏_{i < m} c(i, y)`. -/
theorem symmetric_positive_hadamard_with_caps (c : PTm 2) (H m y : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps c H m y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant H m) ⋏
      rationalLE (determinant H m) (RationalScalarDeterminantGaussianEmbedding.product c m y) := by
  have cert := symmetric_positive_certificate H m hSym hPos
  exact factored_self_column_hadamard pivotWeight c H (scaledFactor H m) m (pairT H m) y cert
    (factored_self_nonneg_caps_of_diagonal pivotWeight c H (scaledFactor H m) m (pairT H m) y cert hCaps)
    (factored_self_column_caps_of_diagonal pivotWeight c H (scaledFactor H m) m (pairT H m) y cert hCaps)

/-- **Hadamard's inequality for positive-definite symmetric rational matrices**:
if `H` is symmetric (`symmetric H m`) with strictly positive Schur-complement pivots
(`positivePivots H m`), then `0 ≤ det H ≤ ∏_{i < m} H_{i, i}`. -/
theorem symmetric_positive_hadamard (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant H m) ⋏
      rationalLE (determinant H m) (RationalTriangularDeterminant.diagonalProduct H m) :=
  symmetric_positive_hadamard_with_caps diagCellBody H m H hSym hPos (gram_diagonal_caps_self H m)

/-- Gram Hadamard inequality for positive-definite symmetric rational matrices:
if `H` is symmetric with positive pivots and `(Yᵀ H Y)_{i, i} ≤ c(i, y)` for `i < m`, then
`0 ≤ det(Yᵀ H Y) ≤ ∏_{i < m} c(i, y)`. -/
theorem symmetric_positive_gram_hadamard (c : PTm 2) (H Y m y : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps c (gramMatrix H Y m) m y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m)
        (RationalScalarDeterminantGaussianEmbedding.product c m y) := by
  have cert := symmetric_positive_certificate H m hSym hPos
  exact factored_gram_column_hadamard pivotWeight c H (scaledFactor H m) Y m (pairT H m) y cert
    (factored_gram_nonneg_caps_of_diagonal pivotWeight c H (scaledFactor H m) Y m (pairT H m) y cert hCaps)
    (factored_column_caps_of_gram_diagonal pivotWeight c H (scaledFactor H m) Y m (pairT H m) y cert hCaps)

/-- Gram diagonal Hadamard inequality: if `H` is symmetric with positive pivots, then for any `Y`,
`0 ≤ det(Yᵀ H Y) ≤ ∏_{i < m} (Yᵀ H Y)_{i, i}`. -/
theorem symmetric_positive_gram_diagonal_hadamard (H Y m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m)
        (RationalTriangularDeterminant.diagonalProduct (gramMatrix H Y m) m) :=
  symmetric_positive_gram_hadamard diagCellBody H Y m (gramMatrix H Y m) hSym hPos
    (gram_diagonal_caps_self (gramMatrix H Y m) m)

/-- Metric bound for `det(Yᵀ H Y)` when `H` is symmetric with positive pivots and the diagonal
entries of `Yᵀ H Y` are bounded by `a(i, y) / d(i, y)`. -/
theorem symmetric_positive_gram_bounded (a d : PTm 2) (H Y m y : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps (ratioBody a d) (gramMatrix H Y m) m y) :
    Γ ⊢[PRAAx] bounded (embed (determinant (gramMatrix H Y m) m)) (natProd a m y) (natProd d m y) := by
  have hHad := symmetric_positive_gram_hadamard (ratioBody a d) H Y m y hSym hPos hCaps
  exact fraction_product_bounded (determinant (gramMatrix H Y m) m) a d m y hd hHad.andE₁ hHad.andE₂

/-- Nonvanishing and denominator-cleared integer ceiling for `Q = det(Yᵀ H Y)` from symmetry,
positive pivots, `det Y ≠ 0`, positive-denominator column caps on `Yᵀ H Y`, and a rational product
cross bound `(∏ a) · bot ≤ top · (∏ d)`. -/
theorem symmetric_positive_gram_ceiling (a d : PTm 2) (H Y m y bot top : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps (ratioBody a d) (gramMatrix H Y m) m y)
    (cross : Γ ⊢[PRAAx] le (natProd a m y * bot) (top * natProd d m y)) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ le (zabs (numeratorOf Q) * bot) (top * denominatorOf Q) := by
  intro Q
  have hH := symmetric_positive_nonzero H m hSym hPos
  have hNZ := (gram_matrix_value two H Y m
    LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.prime_two hH hY).andE₁
  have hBnd := symmetric_positive_gram_bounded a d H Y m y hSym hPos hd hCaps
  exact .andI hNZ (cross_bound Q (natProd a m y) (natProd d m y) bot top
    (natProd_pos d m y hd) hBnd cross)

/-- Nonvanishing and denominator-cleared integer ceiling directly for `Q = det H` from symmetry,
positive pivots, positive-denominator column caps on `H`, and `(∏ a) · bot ≤ top · (∏ d)`. -/
theorem symmetric_positive_ceiling (a d : PTm 2) (H m y bot top : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps (ratioBody a d) H m y)
    (cross : Γ ⊢[PRAAx] le (natProd a m y * bot) (top * natProd d m y)) :
    let Q := determinant H m
    Γ ⊢[PRAAx] nonzero Q ⋏ le (zabs (numeratorOf Q) * bot) (top * denominatorOf Q) := by
  intro Q
  have hNZ := symmetric_positive_nonzero H m hSym hPos
  have hHad := symmetric_positive_hadamard_with_caps (ratioBody a d) H m y hSym hPos hCaps
  have hBnd := fraction_product_bounded Q a d m y hd hHad.andE₁ hHad.andE₂
  exact .andI hNZ (cross_bound Q (natProd a m y) (natProd d m y) bot top
    (natProd_pos d m y hd) hBnd cross)

#print axioms factored_gram_cell_eq_weighted_gram
#print axioms factored_gram_diagonal_eq
#print axioms factored_self_diagonal_eq
#print axioms gram_diagonal_cap_at
#print axioms gram_diagonal_caps_self
#print axioms factored_gram_diagonal_nonneg
#print axioms factored_self_diagonal_nonneg
#print axioms factored_column_caps_of_gram_diagonal
#print axioms factored_gram_nonneg_caps_of_diagonal
#print axioms factored_self_column_caps_of_diagonal
#print axioms factored_self_nonneg_caps_of_diagonal
#print axioms factored_self_column_hadamard
#print axioms factored_gram_column_hadamard
#print axioms symmetric_positive_hadamard_caps
#print axioms symmetric_positive_hadamard_with_caps
#print axioms symmetric_positive_hadamard
#print axioms symmetric_positive_gram_hadamard
#print axioms symmetric_positive_gram_diagonal_hadamard
#print axioms symmetric_positive_gram_bounded
#print axioms symmetric_positive_gram_ceiling
#print axioms symmetric_positive_ceiling

end LeanProofs.IPRA.Analysis.RationalPositiveDefiniteHadamard
