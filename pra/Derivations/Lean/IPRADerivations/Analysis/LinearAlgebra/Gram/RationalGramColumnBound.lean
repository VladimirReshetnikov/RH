import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramColumnHadamard
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramCertificate
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalEmbeddedBound

/-! # Per-column natural-fraction bounds for rational Gram determinants

Extends `RowGramColumnHadamard` to rational Gram determinants `Q = det(Yᵀ H Y)`.
When each column `i < m` has weighted squared norm bounded by a natural ratio
`a(i, y) / d(i, y)` with `1 ≤ d(i, y)`, Hadamard's bound yields both
`bounded (embed Q) (∏_{i < m} a(i, y)) (∏_{i < m} d(i, y))` and direct
cross-multiplied ceiling comparisons. Also exports the exact-diagonal
Hadamard bounds without cap hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalGramColumnBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open ComplexLogarithmRemainder (normSq normSq_code)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianPositiveRealArithmetic (sign numerator natural_representation)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalL1 (nonnegative_of_representation nonnegative_of_lower)
open GaussianRationalMetric (bounded bounded_of_cleared comparison_to_cleared)
open GaussianRationalSyntheticBounds (natCode)
open GaussianScalarDeterminant (scalarDet)
open RationalArgmin (rationalLE rationalEq eq_le transitive denominator_positive)
open RationalArithmetic (multiply represents)
open RationalEmbeddedBound (cross_bound)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalGaussianEmbedding (embed embed_eq_iff embed_from_representation native
  scalarZero scalarOne scalar_zero_represents)
open RationalGramBound (ratio ratio_represents ratio_sign)
open RationalGramCertificate (sameCells factored_frame factored_nonzero)
open RationalGramDiagonal (positiveWeights certified certified_frame certified_nonzero)
open RationalGramFrame (framed framed_determinant)
open RationalGramHadamard (weight gram_value)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalPrimeValuation (nonzero)
open RationalRepresentations (represents_multiply)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant product subst_product
  product_zero product_succ)
open RationalSupMetric (numeratorOf denominatorOf)
open RowGramColumnHadamard (columnCaps nonnegCaps diagonalProduct column_weighted_gram_hadamard
  diagonal_weighted_gram_hadamard)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowWeightedGram (weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Per-column and exact-diagonal Hadamard bounds for rational Gram matrices -/

/-- Per-column Hadamard bound for `det(Yᵀ H Y)` using a frame `(A, w)` of `b` rows. -/
theorem framed_column_hadamard (w c : PTm 2) (A H Y b m x y : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ scalarDet (weightedGram w A b m x) m)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w c (framed A Y b m) b m x y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m) (product c m y) := by
  have real := weighted_gram_real_nonnegative w (framed A Y b m) b m x hb
  have e : Γ ⊢[PRAAx] rationalEq (determinant (gramMatrix H Y m) m)
      (determinantValue w (framed A Y b m) b m x) :=
    (embed_eq_iff _ _).iffMp ((framed_determinant w A H Y b m x hH).eqTrans real.andE₁)
  have back : Γ ⊢[PRAAx] rationalEq (determinantValue w (framed A Y b m) b m x)
      (determinant (gramMatrix H Y m) m) := e.eqSymm
  exact .andI (transitive real.andE₂ (eq_le back))
    (transitive (eq_le e)
      (column_weighted_gram_hadamard w c (framed A Y b m) b m x y hNN hCaps))

/-- Per-column Hadamard bound in the coordinate case where `det H` is the weight product. -/
theorem gram_column_hadamard (w c : PTm 2) (H Y m x y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ qprod (weight w) m x)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w c (matrix Y m m) m m x y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m) (product c m y) := by
  have real := weighted_gram_real_nonnegative w (matrix Y m m) m m x hm
  have e : Γ ⊢[PRAAx] rationalEq (determinant (gramMatrix H Y m) m)
      (determinantValue w (matrix Y m m) m m x) := gram_value w H Y m x hm hH
  have back : Γ ⊢[PRAAx] rationalEq (determinantValue w (matrix Y m m) m m x)
      (determinant (gramMatrix H Y m) m) := e.eqSymm
  exact .andI (transitive real.andE₂ (eq_le back))
    (transitive (eq_le e)
      (column_weighted_gram_hadamard w c (matrix Y m m) m m x y hNN hCaps))

/-- Per-column Hadamard bound for the certified metric `Lᵀ D₀ L`. -/
theorem certified_column_hadamard (w c : PTm 2) (L Y m x y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w c (framed (matrix L m m) Y m m) m m x y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix (certified w L m x) Y m) m) ⋏
      rationalLE (determinant (gramMatrix (certified w L m x) Y m) m) (product c m y) :=
  framed_column_hadamard w c (matrix L m m) (certified w L m x) Y m m x y hm
    (certified_frame w L m x) hNN hCaps

/-- Per-column Hadamard bound for a metric `H` with a cellwise certificate `H = Lᵀ D₀ L`. -/
theorem factored_column_hadamard (w c : PTm 2) (H L Y m x y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w c (framed (matrix L m m) Y m m) m m x y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m) (product c m y) :=
  framed_column_hadamard w c (matrix L m m) H Y m m x y hm
    (factored_frame w H L m x cert) hNN hCaps

/-- Exact-diagonal Hadamard bound for `det(Yᵀ H Y)` using a frame `(A, w)`. -/
theorem framed_diagonal_hadamard (w : PTm 2) (A H Y b m x : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ scalarDet (weightedGram w A b m x) m) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m) (diagonalProduct w (framed A Y b m) b m x) := by
  have real := weighted_gram_real_nonnegative w (framed A Y b m) b m x hb
  have e : Γ ⊢[PRAAx] rationalEq (determinant (gramMatrix H Y m) m)
      (determinantValue w (framed A Y b m) b m x) :=
    (embed_eq_iff _ _).iffMp ((framed_determinant w A H Y b m x hH).eqTrans real.andE₁)
  have back : Γ ⊢[PRAAx] rationalEq (determinantValue w (framed A Y b m) b m x)
      (determinant (gramMatrix H Y m) m) := e.eqSymm
  exact .andI (transitive real.andE₂ (eq_le back))
    (transitive (eq_le e)
      (diagonal_weighted_gram_hadamard w (framed A Y b m) b m x))

/-- Exact-diagonal Hadamard bound for the certified metric `Lᵀ D₀ L`. -/
theorem certified_diagonal_hadamard (w : PTm 2) (L Y m x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix (certified w L m x) Y m) m) ⋏
      rationalLE (determinant (gramMatrix (certified w L m x) Y m) m)
        (diagonalProduct w (framed (matrix L m m) Y m m) m m x) :=
  framed_diagonal_hadamard w (matrix L m m) (certified w L m x) Y m m x hm
    (certified_frame w L m x)

/-- Exact-diagonal Hadamard bound for a metric `H` with a cellwise certificate `H = Lᵀ D₀ L`. -/
theorem factored_diagonal_hadamard (w : PTm 2) (H L Y m x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m)
        (diagonalProduct w (framed (matrix L m m) Y m m) m m x) :=
  framed_diagonal_hadamard w (matrix L m m) H Y m m x hm (factored_frame w H L m x cert)

/-! ## Per-column natural-fraction caps and product bounds -/

/-- Rational ratio body `(i, y) ↦ a(i, y) / d(i, y)`. -/
def ratioBody (a d : PTm 2) : PTm 2 :=
  ratio (inst2 a (var 0) (var 1)) (inst2 d (var 0) (var 1))

private theorem ratio_body_at (a d : PTm 2) (i y : PTm n) :
    inst2 (ratioBody a d) i y = ratio (inst2 a i y) (inst2 d i y) := by
  unfold ratioBody ratio
  rw [inst2, RationalIntegerNormalization.subst_normalize]
  simp only [ZT.ofNat, ZT.subst, subst_inst2, PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Every denominator `d(i, y)` for `i < m` is at least `1`. -/
def positiveDens (d : PTm 2) (m y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ le one (inst2 d (var 0) (Syn.shift y)))

ipra_subst positiveDens [subst_lt, subst_le, subst_inst2, Syn.subst_shift, Syn.shift_subst]

/-- Finite natural product `∏_{i < m} f(i, y)`. -/
def natProd (f : PTm 2) (m y : PTm n) : PTm n := ap2 (prodF f) m y

ipra_subst natProd [subst_ap2]

/-- A product of denominators `d(i, y) ≥ 1` is at least `1`. -/
theorem natProd_pos (d : PTm 2) (m y : PTm n) (hd : Γ ⊢[PRAAx] positiveDens d m y) :
    Γ ⊢[PRAAx] le one (natProd d m y) :=
  prod_one_le_bounded d y m hd

/-- Every per-column cap `a(i, y) / d(i, y)` is nonnegative when `1 ≤ d(i, y)`. -/
theorem ratioBody_nonneg (a d : PTm 2) (m y : PTm n) (hd : Γ ⊢[PRAAx] positiveDens d m y) :
    Γ ⊢[PRAAx] nonnegCaps (ratioBody a d) m y := by
  refine .allI (.impI ?_)
  have di : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx]
      le one (inst2 d (var 0) (Syn.shift y)) :=
    hd.allOpen.wk.impE Prf.hyp0
  rw [ratio_body_at]
  exact ratio_sign (inst2 a (var 0) (Syn.shift y)) (inst2 d (var 0) (Syn.shift y)) di

private theorem mul_natural_representation (a b u v D E : PTm n)
    (ha : Γ ⊢[PRAAx] represents a (ZT.ofNat u) D)
    (hb : Γ ⊢[PRAAx] represents b (ZT.ofNat v) E) :
    Γ ⊢[PRAAx] represents (multiply a b) (ZT.ofNat (u*v)) (D*E) := by
  refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) (represents_multiply _ _ _ _ _ _ ha hb)
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]

private theorem ofNat_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a) (ZT.ofNat b) := by
  apply ZT.derive
  simp only [ZT.toZ_ofNat, natEq h]

private def ratioProdInv (a d : PTm 2) (m y j : PTm n) : Fm PTm n :=
  le j m ⟶ represents (product (ratioBody a d) j y) (ZT.ofNat (natProd a j y)) (natProd d j y)

ipra_subst ratioProdInv [subst_le, RationalArithmetic.subst_represents, subst_product,
  subst_natProd, ZT.subst_ofNat]

/-- The rational product `∏_{i < m} (a(i, y) / d(i, y))` represents the natural fraction
`(∏_{i < m} a(i, y)) / (∏_{i < m} d(i, y))`. -/
theorem product_ratio_represents (a d : PTm 2) (m y : PTm n)
    (hd : Γ ⊢[PRAAx] positiveDens d m y) :
    Γ ⊢[PRAAx] represents (product (ratioBody a d) m y) (ZT.ofNat (natProd a m y)) (natProd d m y) := by
  have all : Γ ⊢[PRAAx] .all (ratioProdInv a d (Syn.shift m) (Syn.shift y) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_ratioProdInv]
    · exact .impI (scalar_congr (product_zero (ratioBody a d) _).eqSymm
        (ofNat_congr (prod_zero a _).eqSymm) (prod_zero d _).eqSymm
        (normalize_preserves_value (ZT.ofNat one) one (le_refl one)))
    · refine .impI ?_
      let Δ := le (succ (var 0)) (Syn.shift m) ::
        ratioProdInv a d (Syn.shift m) (Syn.shift y) (var 0) :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] le (succ (var 0)) (Syn.shift m) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] represents (product (ratioBody a d) (var 0) (Syn.shift y))
          (ZT.ofNat (natProd a (var 0) (Syn.shift y))) (natProd d (var 0) (Syn.shift y)) :=
        Prf.hyp1.impE (le_trans (le_succ_self (var 0)) hk)
      have di : Δ ⊢[PRAAx] le one (inst2 d (var 0) (Syn.shift y)) :=
        hd.allOpen.wk.wk.impE hk
      have cur := ratio_represents (inst2 a (var 0) (Syn.shift y))
        (inst2 d (var 0) (Syn.shift y)) di
      rw [← ratio_body_at] at cur
      exact scalar_congr (product_succ (ratioBody a d) (var 0) (Syn.shift y)).eqSymm
        (ofNat_congr (prod_succ a (var 0) (Syn.shift y)).eqSymm)
        (prod_succ d (var 0) (Syn.shift y)).eqSymm
        (mul_natural_representation _ _ _ _ _ _ ih cur)
  have hit : Γ ⊢[PRAAx] ratioProdInv a d m y m := by
    ipra_simpa_inst [subst_ratioProdInv] using all.allE m
  exact hit.impE (le_refl m)

private theorem natural_norm (X : PTm n) :
    Γ ⊢[PRAAx] normSq (native (ZT.ofNat X)) ≐ X*X := by
  apply deriveNat
  rw [native, normSq_code]
  simp [ZT.toZ_ofNat, pow_two]

/-- A nonnegative rational bounded by `∏_{i < m} (a(i, y) / d(i, y))` is bounded by the
natural fraction `(∏_{i < m} a(i, y)) / (∏_{i < m} d(i, y))`. -/
theorem fraction_product_bounded (Q : PTm n) (a d : PTm 2) (m y : PTm n)
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (lower : Γ ⊢[PRAAx] rationalLE (natCode zero) Q)
    (upper : Γ ⊢[PRAAx] rationalLE Q (product (ratioBody a d) m y)) :
    Γ ⊢[PRAAx] bounded (embed Q) (natProd a m y) (natProd d m y) := by
  let U := natProd a m y
  let V := natProd d m y
  let X := numerator Q
  let qd := denominatorOf Q
  have hz : Γ ⊢[PRAAx] sign (scalarZero : PTm n) :=
    nonnegative_of_representation _ zero one (le_refl one) (scalar_zero_represents one)
  have rq := natural_representation Q (nonnegative_of_lower scalarZero Q hz lower)
  have rc := product_ratio_represents a d m y hd
  have hV := natProd_pos d m y hd
  have cmp : Γ ⊢[PRAAx] le (V*X) (U*qd) := comparison_to_cleared Q _ X U qd V rq rc upper
  refine bounded_of_cleared (embed Q) (native (ZT.ofNat X)) qd U V (denominator_positive Q) hV
    (embed_from_representation Q _ _ rq) ?_
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] (V*X)*(V*X) ≐ (V*V)*(X*X)).eqTrans
      (congrMul (.eqRefl _) (natural_norm X).eqSymm))
    (by ipra_ring) (Common.mul_le_mul cmp cmp)

/-- Framed per-column Gram determinant bound as one natural fraction. -/
theorem framed_column_bounded (w a d : PTm 2) (A H Y b m x y : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ scalarDet (weightedGram w A b m x) m)
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed A Y b m) b m x y) :
    Γ ⊢[PRAAx] bounded (embed (determinant (gramMatrix H Y m) m)) (natProd a m y) (natProd d m y) := by
  have h := framed_column_hadamard w (ratioBody a d) A H Y b m x y hb hH
    (ratioBody_nonneg a d m y hd) hCaps
  exact fraction_product_bounded _ a d m y hd h.andE₁ h.andE₂

/-- Certified per-column Gram determinant bound as one natural fraction. -/
theorem certified_column_bounded (w a d : PTm 2) (L Y m x y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed (matrix L m m) Y m m) m m x y) :
    Γ ⊢[PRAAx] bounded (embed (determinant (gramMatrix (certified w L m x) Y m) m))
      (natProd a m y) (natProd d m y) :=
  framed_column_bounded w a d (matrix L m m) (certified w L m x) Y m m x y hm
    (certified_frame w L m x) hd hCaps

/-- Factored per-column Gram determinant bound as one natural fraction. -/
theorem factored_column_bounded (w a d : PTm 2) (H L Y m x y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed (matrix L m m) Y m m) m m x y) :
    Γ ⊢[PRAAx] bounded (embed (determinant (gramMatrix H Y m) m))
      (natProd a m y) (natProd d m y) :=
  framed_column_bounded w a d (matrix L m m) H Y m m x y hm
    (factored_frame w H L m x cert) hd hCaps

/-- Cross-multiplied per-column Gram determinant ceiling for a certified metric `Lᵀ D₀ L`. -/
theorem certified_column_ceiling (w a d : PTm 2) (L Y m x y bot top : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m))
    (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed (matrix L m m) Y m m) m m x y)
    (cross : Γ ⊢[PRAAx] le (natProd a m y*bot) (top*natProd d m y)) :
    let Q := determinant (gramMatrix (certified w L m x) Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ le (zabs (numeratorOf Q)*bot) (top*denominatorOf Q) := by
  intro Q
  have hH := certified_nonzero w L m x pos hL
  have hQ := (gram_matrix_value two (certified w L m x) Y m
    AnalyticNumberTheory.PhiLower.prime_two hH hY).andE₁
  exact .andI hQ (cross_bound Q (natProd a m y) (natProd d m y) bot top (natProd_pos d m y hd)
    (certified_column_bounded w a d L Y m x y hm hd hCaps) cross)

/-- Cross-multiplied per-column Gram determinant ceiling for a metric `H` with a
cellwise certificate `H = Lᵀ D₀ L`. -/
theorem factored_column_ceiling (w a d : PTm 2) (H L Y m x y bot top : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m))
    (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed (matrix L m m) Y m m) m m x y)
    (cross : Γ ⊢[PRAAx] le (natProd a m y*bot) (top*natProd d m y)) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ le (zabs (numeratorOf Q)*bot) (top*denominatorOf Q) := by
  intro Q
  have hH := factored_nonzero w H L m x cert pos hL
  have hQ := (gram_matrix_value two H Y m
    AnalyticNumberTheory.PhiLower.prime_two hH hY).andE₁
  exact .andI hQ (cross_bound Q (natProd a m y) (natProd d m y) bot top (natProd_pos d m y hd)
    (factored_column_bounded w a d H L Y m x y hm cert hd hCaps) cross)

#print axioms framed_column_hadamard
#print axioms gram_column_hadamard
#print axioms certified_column_hadamard
#print axioms factored_column_hadamard
#print axioms framed_diagonal_hadamard
#print axioms certified_diagonal_hadamard
#print axioms factored_diagonal_hadamard
#print axioms product_ratio_represents
#print axioms fraction_product_bounded
#print axioms framed_column_bounded
#print axioms certified_column_bounded
#print axioms factored_column_bounded
#print axioms certified_column_ceiling
#print axioms factored_column_ceiling

end LeanProofs.IPRA.Analysis.RationalGramColumnBound
