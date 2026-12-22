import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular

/-!
# Slices, row permutations and arithmetic of rectangular blocks

The lemmas here use the original `RationalLocalDefect` names. They apply to
rectangular matrices before any hypothesis on a local lattice. Cutting rows
and columns gives the four pieces used by `RationalBlockPartitions.blocks`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalLocalDefect

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalAlgebra (add_congr multiply_congr negative_congr)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalBlockMatrices (subMat subst_subMat subMat_at hcatMat subst_hcatMat hcatMat_left
  hcatMat_right vcatMat subst_vcatMat vcatMat_top vcatMat_bot blockDiagMat shiftPermMat
  subst_shiftPermMat shiftPermIdx_lt shiftPermIdx_ge matMul_shiftPerm_left)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matNeg subst_matNeg matNeg_at
  matAdd subst_matAdd matAdd_at
  matAdd_zero_left matAdd_zero_right matAdd_neg_cancel matAdd_assoc matAdd_congr_matEq
  matEq_hcatMat matEq_vcatMat blockLowerTri blockUpperTri)
open RationalLocalLattice (subMat_zero_at zeroRowsFrom subst_zeroRowsFrom zeroRowsFrom_at)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subMat_congr_args {A A' r0 r0' c0 c0' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hr : Γ ⊢[PRAAx] r0 ≐ r0') (hc : Γ ⊢[PRAAx] c0 ≐ c0')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] subMat A r0 c0 M N ≐ subMat A' r0' c0' M' N' := by
  ipra_congr_app subMat [hA, hr, hc, hM, hN] using [subst_subMat]

theorem integralRect_subMat (p A r0 c0 M N M' N' : PTm n)
    (hM : Γ ⊢[PRAAx] le (r0 + M) M') (hN : Γ ⊢[PRAAx] le (c0 + N) N')
    (hA : Γ ⊢[PRAAx] integralRect p A M' N') :
    Γ ⊢[PRAAx] integralRect p (subMat A r0 c0 M N) M N := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hM, hN, hA] using
    [subst_integral, subst_integralRect, subst_cell, subst_subMat]
  refine integral_congr (.eqRefl _) (subMat_at _ _ _ _ _ _ _ hi hj).eqSymm ?_
  exact integralRect_at hA (lt_of_lt_of_le (Order.add_lt_add_left _ hi) hM)
    (lt_of_lt_of_le (Order.add_lt_add_left _ hj) hN)

/-- Both row blocks of an integral matrix are integral, even for an empty block. -/
theorem integralRect_splitRows {p A M K N : PTm n}
    (h : Γ ⊢[PRAAx] integralRect p A (M + K) N) :
    Γ ⊢[PRAAx] integralRect p (subMat A zero zero M N) M N ⋏
      integralRect p (subMat A M zero K N) K N :=
  .andI (RationalLocalLattice.integralRect_subMat_zero p A M N (M + K) N
      (le_add_right M K) (le_refl N) h)
    (integralRect_subMat p A M zero K N (M + K) N (le_refl _) (Order.le_of_eq (zero_add N)) h)

/-- Cut an integral matrix at a column boundary. -/
theorem integralRect_splitCols {p A M N K : PTm n}
    (h : Γ ⊢[PRAAx] integralRect p A M (N + K)) :
    Γ ⊢[PRAAx] integralRect p (subMat A zero zero M N) M N ⋏
      integralRect p (subMat A zero N M K) M K :=
  .andI (RationalLocalLattice.integralRect_subMat_zero p A M N M (N + K)
      (le_refl M) (le_add_right N K) h)
    (integralRect_subMat p A zero N M K M (N + K) (Order.le_of_eq (zero_add M)) (le_refl _) h)

/-- Three contiguous column blocks, with offsets into the original matrix. -/
theorem integralRect_splitCols3 {p A M N U K : PTm n}
    (h : Γ ⊢[PRAAx] integralRect p A M (N + (U + K))) :
    Γ ⊢[PRAAx] integralRect p (subMat A zero zero M N) M N ⋏
      integralRect p (subMat A zero N M U) M U ⋏
      integralRect p (subMat A zero (N + U) M K) M K :=
  .andI (integralRect_splitCols h).andE₁ (.andI
    (integralRect_subMat p A zero N M U M (N + (U + K)) (Order.le_of_eq (zero_add M))
      (add_le_add_left N (le_add_right U K)) h)
    (integralRect_subMat p A zero (N + U) M K M (N + (U + K))
      (Order.le_of_eq (zero_add M)) (Order.le_of_eq (add_assoc N U K)) h))

theorem matEq_subMat {A B r0 c0 M N M' N' : PTm n}
    (hM : Γ ⊢[PRAAx] le (r0 + M) M') (hN : Γ ⊢[PRAAx] le (c0 + N) N')
    (hAB : Γ ⊢[PRAAx] matEq A B M' N') :
    Γ ⊢[PRAAx] matEq (subMat A r0 c0 M N) (subMat B r0 c0 M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hM, hN, hAB] using
    [subst_matEq, subst_rationalEq, subst_cell, subst_subMat]
  refine rationalEq_of_lookups (subMat_at _ _ _ _ _ _ _ hi hj) (subMat_at _ _ _ _ _ _ _ hi hj) ?_
  exact matEq_at hAB (lt_of_lt_of_le (Order.add_lt_add_left _ hi) hM)
    (lt_of_lt_of_le (Order.add_lt_add_left _ hj) hN)

open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)

/-- Transpose interchanges the two intervals of a slice. Both tables copy
the original entries exactly, including unreduced fractions. -/
theorem subMat_transpose_code {A M N r c u v : PTm n}
    (hr : Γ ⊢[PRAAx] le (r + u) M) (hc : Γ ⊢[PRAAx] le (c + v) N) :
    Γ ⊢[PRAAx] subMat (transpose A M N) c r v u ≐ transpose (subMat A r c u v) u v := by
  ipra_table_ext [hi, hj] with [hr, hc] using [subst_subMat, subst_transpose]
  exact (subMat_at _ _ _ _ _ _ _ hi hj).eqTrans
    ((transpose_lookup _ _ _ _ _ (lt_of_lt_of_le (Order.add_lt_add_left _ hi) hc)
      (lt_of_lt_of_le (Order.add_lt_add_left _ hj) hr)).eqTrans
      ((transpose_lookup _ _ _ _ _ hi hj).eqTrans (subMat_at _ _ _ _ _ _ _ hj hi)).eqSymm)

/-! Entrywise operations commute with restriction at the level of table
codes. No assumption on the encoding of the input entries is needed. -/

theorem subMat_zeroMat_code {M N r c u v : PTm n}
    (hr : Γ ⊢[PRAAx] le (r + u) M) (hc : Γ ⊢[PRAAx] le (c + v) N) :
    Γ ⊢[PRAAx] subMat (zeroMat M N) r c u v ≐ zeroMat u v := by
  ipra_table_ext [hi, hj] with [hr, hc] using [subst_subMat, subst_zeroMat]
  refine (subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  exact (zeroMat_at _ _ _ _ (le_trans (Order.add_lt_add_left _ hi) hr)
    (le_trans (Order.add_lt_add_left _ hj) hc)).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm

theorem subMat_matAdd_code {A B M N r c u v : PTm n}
    (hr : Γ ⊢[PRAAx] le (r + u) M) (hc : Γ ⊢[PRAAx] le (c + v) N) :
    Γ ⊢[PRAAx] subMat (matAdd A B M N) r c u v ≐
      matAdd (subMat A r c u v) (subMat B r c u v) u v := by
  ipra_table_ext [hi, hj] with [hr, hc] using [subst_subMat, subst_matAdd]
  refine (subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (matAdd_at _ _ _ _ _ _ (le_trans (Order.add_lt_add_left _ hi) hr)
    (le_trans (Order.add_lt_add_left _ hj) hc)).eqTrans ?_
  exact ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans (add_congr
    (subMat_at _ _ _ _ _ _ _ hi hj) (subMat_at _ _ _ _ _ _ _ hi hj))).eqSymm

theorem subMat_matNeg_code {A M N r c u v : PTm n}
    (hr : Γ ⊢[PRAAx] le (r + u) M) (hc : Γ ⊢[PRAAx] le (c + v) N) :
    Γ ⊢[PRAAx] subMat (matNeg A M N) r c u v ≐ matNeg (subMat A r c u v) u v := by
  ipra_table_ext [hi, hj] with [hr, hc] using [subst_subMat, subst_matNeg]
  refine (subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (matNeg_at _ _ _ _ _ (le_trans (Order.add_lt_add_left _ hi) hr)
    (le_trans (Order.add_lt_add_left _ hj) hc)).eqTrans ?_
  exact ((matNeg_at _ _ _ _ _ hi hj).eqTrans (negative_congr (subMat_at _ _ _ _ _ _ _ hi hj))).eqSymm

open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at)

theorem subMat_scaleMat_code {s A M N r c u v : PTm n}
    (hr : Γ ⊢[PRAAx] le (r + u) M) (hc : Γ ⊢[PRAAx] le (c + v) N) :
    Γ ⊢[PRAAx] subMat (scaleMat s A M N) r c u v ≐ scaleMat s (subMat A r c u v) u v := by
  ipra_table_ext [hi, hj] with [hr, hc] using [subst_subMat, subst_scaleMat]
  refine (subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (scaleMat_at _ _ _ _ _ _ (le_trans (Order.add_lt_add_left _ hi) hr)
    (le_trans (Order.add_lt_add_left _ hj) hc)).eqTrans ?_
  exact ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans
    (multiply_congr (.eqRefl _) (subMat_at _ _ _ _ _ _ _ hi hj))).eqSymm

/-- Any contiguous principal square of the identity has the identity code. -/
theorem subMat_identityMat_code {M r u : PTm n} (hr : Γ ⊢[PRAAx] le (r + u) M) :
    Γ ⊢[PRAAx] subMat (identityMat M) r r u u ≐ identityMat u := by
  ipra_table_ext [hi, hj] with [hr] using [subst_subMat, subst_identityMat]
  ipra_scope [i, j] _ _ shifting [r]
  refine (subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  have a := lt_of_lt_of_le (Order.add_lt_add_left r' hi) hr
  have b := lt_of_lt_of_le (Order.add_lt_add_left r' hj) hr
  ipra_cases (eq_or_ne i j) as [h, ne] with [hi, hj, a, b]
  · exact (identityMat_diag _ _ _ a b (congrAdd (.eqRefl _) h)).eqTrans
      (identityMat_diag _ _ _ hi hj h).eqSymm
  · exact (identityMat_off _ _ _ a b (.impI (ne.wk.impE (add_left_cancel Prf.hyp0)))).eqTrans
      (identityMat_off _ _ _ hi hj ne).eqSymm

/-- Taking a slice of a slice adds the row and column offsets. -/
theorem matEq_nested_subMat (A r0 c0 M N r1 c1 m k : PTm n)
    (hm : Γ ⊢[PRAAx] le (r1 + m) M) (hn : Γ ⊢[PRAAx] le (c1 + k) N) :
    Γ ⊢[PRAAx] matEq (subMat (subMat A r0 c0 M N) r1 c1 m k)
      (subMat A (r0 + r1) (c0 + c1) m k) m k := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hm, hn] using [subst_cell, subst_rationalEq, subst_subMat]
  refine rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_)
  refine (subMat_at _ _ _ _ _ _ _
    (lt_of_lt_of_le (Order.add_lt_add_left _ hi) hm)
    (lt_of_lt_of_le (Order.add_lt_add_left _ hj) hn)).eqTrans ?_
  exact (cell_congr (.eqRefl _) (add_assoc _ _ _).eqSymm (add_assoc _ _ _).eqSymm).eqTrans
    (subMat_at _ _ _ _ _ _ _ hi hj).eqSymm

theorem matEq_subMat_vcat_top (A B M1 M2 N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (vcatMat A B M1 M2 N) zero zero M1 N) A M1 N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_subMat, subst_vcatMat]
  refine rationalEq_of_eq ((subMat_zero_at _ _ _ _ _ hi hj).eqTrans ?_)
  exact vcatMat_top _ _ _ _ _ _ _ hi hj

theorem matEq_subMat_vcat_bot (A B M1 M2 N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (vcatMat A B M1 M2 N) M1 zero M2 N) B M2 N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_subMat, subst_vcatMat]
  refine rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_)
  refine (cell_congr (.eqRefl _) (.eqRefl _) (zero_add _)).eqTrans ?_
  refine (vcatMat_bot _ _ _ _ _ _ _ (le_add_right _ _) (Order.add_lt_add_left _ hi) hj).eqTrans ?_
  exact cell_congr (.eqRefl _) (add_monus' _ _) (.eqRefl _)

theorem matEq_subMat_hcat_left (A B M N1 N2 : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M N1 N2) zero zero M N1) A M N1 := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_subMat, subst_hcatMat]
  refine rationalEq_of_eq ((subMat_zero_at _ _ _ _ _ hi hj).eqTrans ?_)
  exact hcatMat_left _ _ _ _ _ _ _ hi hj

theorem matEq_subMat_hcat_right (A B M N1 N2 : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M N1 N2) zero N1 M N2) B M N2 := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_subMat, subst_hcatMat]
  refine rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_)
  refine (cell_congr (.eqRefl _) (zero_add _) (.eqRefl _)).eqTrans ?_
  refine (hcatMat_right _ _ _ _ _ _ _ hi (le_add_right _ _) (Order.add_lt_add_left _ hj)).eqTrans ?_
  exact cell_congr (.eqRefl _) (.eqRefl _) (add_monus' _ _)

/-- Restrict the left block to any interval of rows inside the matrix. -/
theorem matEq_subMat_hcat_left_gen (A B r0 m M u c : PTm n)
    (hm : Γ ⊢[PRAAx] le (r0 + m) M) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M u c) r0 zero m u) (subMat A r0 zero m u) m u := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hm] using [subst_cell, subst_rationalEq, subst_subMat, subst_hcatMat]
  refine rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_)
  refine (hcatMat_left _ _ _ _ _ _ _ (lt_of_lt_of_le (Order.add_lt_add_left _ hi) hm)
    (lt_congr (zero_add _).eqSymm (.eqRefl _) hj)).eqTrans ?_
  exact (subMat_at _ _ _ _ _ _ _ hi hj).eqSymm

/-- Restrict the right block to the same interval of rows in its own coordinates. -/
theorem matEq_subMat_hcat_right_gen (A B r0 m M u c : PTm n)
    (hm : Γ ⊢[PRAAx] le (r0 + m) M) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M u c) r0 u m c) (subMat B r0 zero m c) m c := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hm] using [subst_cell, subst_rationalEq, subst_subMat, subst_hcatMat]
  refine rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_)
  refine (hcatMat_right _ _ _ _ _ _ _ (lt_of_lt_of_le (Order.add_lt_add_left _ hi) hm)
    (le_add_right _ _) (Order.add_lt_add_left _ hj)).eqTrans ?_
  exact (cell_congr (.eqRefl _) (.eqRefl _) ((add_monus' _ _).eqTrans (zero_add _).eqSymm)).eqTrans
    (subMat_at _ _ _ _ _ _ _ hi hj).eqSymm

theorem matEq_vcat_subMat (A M1 M2 N : PTm n) :
    Γ ⊢[PRAAx] matEq A
      (vcatMat (subMat A zero zero M1 N) (subMat A M1 zero M2 N) M1 M2 N) (M1 + M2) N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_subMat, subst_vcatMat]
  ipra_scope [i, _] _ _ shifting [M1]
  refine rationalEq_symm (rationalEq_of_eq ?_)
  ipra_cases (lt_or_le i M1') as [top, bottom] with [hi, hj]
  · exact (vcatMat_top _ _ _ _ _ _ _ top hj).eqTrans (subMat_zero_at _ _ _ _ _ top hj)
  · refine (vcatMat_bot _ _ _ _ _ _ _ bottom hi hj).eqTrans ?_
    refine (subMat_at _ _ _ _ _ _ _ (Order.monus_lt_of_le_of_lt_add bottom hi) hj).eqTrans ?_
    exact cell_congr (.eqRefl _) (eq_add_of_le bottom).eqSymm (zero_add _)

theorem matEq_hcat_subMat (A M N1 N2 : PTm n) :
    Γ ⊢[PRAAx] matEq A
      (hcatMat (subMat A zero zero M N1) (subMat A zero N1 M N2) M N1 N2) M (N1 + N2) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_subMat, subst_hcatMat]
  ipra_scope [_, j] _ _ shifting [N1]
  refine rationalEq_symm (rationalEq_of_eq ?_)
  ipra_cases (lt_or_le j N1') as [leftCol, rightCol] with [hi, hj]
  · exact (hcatMat_left _ _ _ _ _ _ _ hi leftCol).eqTrans (subMat_zero_at _ _ _ _ _ hi leftCol)
  · refine (hcatMat_right _ _ _ _ _ _ _ hi rightCol hj).eqTrans ?_
    refine (subMat_at _ _ _ _ _ _ _ hi (Order.monus_lt_of_le_of_lt_add rightCol hj)).eqTrans ?_
    exact cell_congr (.eqRefl _) (zero_add _) (eq_add_of_le rightCol).eqSymm

/-- Take all rows and a range of columns of a slice.
The supplied equation gives the new column offset in the desired form. -/
theorem matEq_subMat_cols (A r c m N j k : PTm n) {d : PTm n}
    (hj : Γ ⊢[PRAAx] le (j + k) N) (hd : Γ ⊢[PRAAx] c + j ≐ d) :
    Γ ⊢[PRAAx] matEq (subMat (subMat A r c m N) zero j m k) (subMat A r d m k) m k :=
  matEq_trans (matEq_nested_subMat A r c m N zero j m k
    (le_congr (zero_add m).eqSymm (.eqRefl _) (le_refl m)) hj)
    (matEq_of_eq (subMat_congr_args (.eqRefl A) (add_zero r) hd (.eqRefl m) (.eqRefl k)))

/-- Split a rectangular slice into adjacent column ranges, starting at any offset. -/
theorem matEq_subMat_hcat (A r c m u v : PTm n) {d : PTm n}
    (hd : Γ ⊢[PRAAx] c + u ≐ d) :
    Γ ⊢[PRAAx] matEq (subMat A r c m (u + v))
      (hcatMat (subMat A r c m u) (subMat A r d m v) m u v) m (u + v) :=
  matEq_trans (matEq_hcat_subMat (subMat A r c m (u + v)) m u v) (matEq_hcatMat
    (matEq_subMat_cols A r c m (u + v) zero u
      (le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u v)) (add_zero c))
    (matEq_subMat_cols A r c m (u + v) u v (le_refl _) hd))

/-- Cut a rectangle along an arbitrary row boundary and an arbitrary column boundary. -/
theorem matEq_rectangular_blocks (A p q u v : PTm n) :
    Γ ⊢[PRAAx] matEq A
      (vcatMat
        (hcatMat (subMat A zero zero p u) (subMat A zero u p v) p u v)
        (hcatMat (subMat A p zero q u) (subMat A p u q v) q u v) p q (u + v))
      (p + q) (u + v) :=
  matEq_trans (matEq_vcat_subMat A p q (u + v))
    (matEq_vcatMat (matEq_subMat_hcat A zero zero p u v (zero_add u))
      (matEq_subMat_hcat A p zero q u v (zero_add u)))

/-- Recover the two column blocks from a presentation of a row slice. -/
theorem matEq_subMat_of_hcat {A X Y r m u v : PTm n}
    (h : Γ ⊢[PRAAx] matEq (subMat A r zero m (u + v)) (hcatMat X Y m u v) m (u + v)) :
    Γ ⊢[PRAAx] matEq (subMat A r zero m u) X m u ⋏ matEq (subMat A r u m v) Y m v := by
  have hm : Γ ⊢[PRAAx] le (zero + m) m := le_congr (zero_add m).eqSymm (.eqRefl _) (le_refl m)
  have hu : Γ ⊢[PRAAx] le (zero + u) (u + v) := le_congr (zero_add u).eqSymm (.eqRefl _) (le_add_right u v)
  exact .andI
    (ipra_chain matEq_trans [matEq_symm (matEq_subMat_cols A r zero m (u + v) zero u hu (zero_add zero)),
      matEq_subMat hm hu h, matEq_subMat_hcat_left X Y m u v])
    (ipra_chain matEq_trans [matEq_symm (matEq_subMat_cols A r zero m (u + v) u v (le_refl _) (zero_add u)),
      matEq_subMat hm (le_refl (u + v)) h, matEq_subMat_hcat_right X Y m u v])

theorem matMul_subMat_rows (A B r0 m M K N : PTm n) (hm : Γ ⊢[PRAAx] le (r0 + m) M) :
    Γ ⊢[PRAAx] matEq (matMul (subMat A r0 zero m K) B m K N)
      (subMat (matMul A B M K N) r0 zero m N) m N :=
  RationalLocalLattice.matMul_row_slice A B r0 m M K N hm

theorem matMul_subMat_cols (A B M K c0 kN N : PTm n) (hn : Γ ⊢[PRAAx] le (c0 + kN) N) :
    Γ ⊢[PRAAx] matEq (matMul A (subMat B zero c0 K kN) M K kN)
      (subMat (matMul A B M K N) zero c0 M kN) M kN := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hn] using [subst_cell, subst_rationalEq, subst_matMul, subst_subMat]
  refine rationalEq_symm (rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_))
  refine (cell_congr (.eqRefl _) (zero_add _) (.eqRefl _)).eqTrans ?_
  refine RationalMatrixAlgebra.matMul_cell_ext hi (lt_of_lt_of_le (Order.add_lt_add_left _ hj) hn) hi hj ?_
  ipra_enter [hk] with [hj] using [subst_cell, subst_subMat, subst_multiply]
  exact multiply_congr (.eqRefl _) ((subMat_at _ _ _ _ _ _ _ hk hj).eqTrans
    (cell_congr (.eqRefl _) (zero_add _) (.eqRefl _))).eqSymm

/-- Restrict a product to row and column intervals by restricting its two
factors. Each dot product copies exactly the same terms, even when the
inner dimension is zero. -/
theorem subMat_matMul_code (A B r c u v M K N : PTm n)
    (hr : Γ ⊢[PRAAx] le (r + u) M) (hc : Γ ⊢[PRAAx] le (c + v) N) :
    Γ ⊢[PRAAx] subMat (matMul A B M K N) r c u v ≐
      matMul (subMat A r zero u K) (subMat B zero c K v) u K v := by
  ipra_table_ext [hi, hj] with [hr, hc] using [subst_subMat, subst_matMul]
  refine (subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine matMul_cell_ext (le_trans (Order.add_lt_add_left _ hi) hr)
    (le_trans (Order.add_lt_add_left _ hj) hc) hi hj ?_
  ipra_enter [hk] with [hi, hj] using [subst_cell, subst_subMat, subst_multiply]
  exact (multiply_congr
    ((subMat_at _ _ _ _ _ _ _ hi hk).eqTrans (cell_congr (.eqRefl _) (.eqRefl _) (zero_add _)))
    ((subMat_at _ _ _ _ _ _ _ hk hj).eqTrans (cell_congr (.eqRefl _) (zero_add _) (.eqRefl _)))).eqSymm

theorem subMat_matMul (A B r0 c0 R C M K N : PTm n)
    (hR : Γ ⊢[PRAAx] le (r0 + R) M) (hC : Γ ⊢[PRAAx] le (c0 + C) N) :
    Γ ⊢[PRAAx] matEq (subMat (matMul A B M K N) r0 c0 R C)
      (matMul (subMat A r0 zero R K) (subMat B zero c0 K C) R K C) R C :=
  matEq_of_eq (subMat_matMul_code A B r0 c0 R C M K N hR hC)

theorem matEq_blockLowerTri_of_subMat_zero (M p q : PTm n)
    (h : Γ ⊢[PRAAx] matEq (subMat M zero p p q) (zeroMat p q) p q) :
    Γ ⊢[PRAAx] matEq M
      (blockLowerTri (subMat M zero zero p p) (subMat M p zero q p) (subMat M p p q q) p q)
      (p + q) (p + q) := by
  unfold blockLowerTri
  exact matEq_trans (matEq_rectangular_blocks M p q p q)
    (matEq_vcatMat (matEq_hcatMat (matEq_refl _ p p) h) (matEq_refl _ q (p + q)))

theorem matEq_blockUpperTri_of_subMat_zero (M p q : PTm n)
    (h : Γ ⊢[PRAAx] matEq (subMat M p zero q p) (zeroMat q p) q p) :
    Γ ⊢[PRAAx] matEq M
      (blockUpperTri (subMat M zero zero p p) (subMat M zero p p q) (subMat M p p q q) p q)
      (p + q) (p + q) := by
  unfold blockUpperTri
  exact matEq_trans (matEq_rectangular_blocks M p q p q)
    (matEq_vcatMat (matEq_refl _ p (p + q)) (matEq_hcatMat h (matEq_refl _ q q)))

theorem matEq_identityMat_blockDiag (u c : PTm n) :
    Γ ⊢[PRAAx] matEq (identityMat (u + c)) (blockDiagMat (identityMat u) (identityMat c) u c)
      (u + c) (u + c) := by
  let I := identityMat (u+c)
  let D := blockDiagMat (identityMat u) (identityMat c) u c
  have split := matEq_vcat_subMat (Γ := Γ) I u c (u+c)
  -- Compute D I on its two row blocks.
  exact matEq_symm (ipra_chain matEq_trans [matEq_symm (matMul_id_right D (u+c) (u+c)),
    matMul_congr_right D (u+c) (u+c) (u+c) split,
    RationalBlockTriangular.matMul_blockDiag_vcat (identityMat u) (identityMat c) _ _ u c (u+c),
    matEq_vcatMat (matMul_id_left _ u (u+c)) (matMul_id_left _ c (u+c)), matEq_symm split])

/-- A zero tail gives a zero bottom block, including when the tail is empty. -/
theorem matEq_bot_of_zeroRowsFrom {A m k N : PTm n}
    (h : Γ ⊢[PRAAx] zeroRowsFrom A m (m + k) N) :
    Γ ⊢[PRAAx] matEq (subMat A m zero k N) (zeroMat k N) k N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [h] using
    [subst_cell, subst_rationalEq, subst_subMat, subst_zeroMat, subst_zeroRowsFrom]
  ipra_scope [i, _] _ _ shifting [m]
  refine rationalEq_of_lookups ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans
    (cell_congr (.eqRefl _) (.eqRefl _) (zero_add _))) (zeroMat_at _ _ _ _ hi hj) ?_
  exact zeroRowsFrom_at h (Order.add_lt_add_left m' hi) (le_add_right m' i) hj

theorem matMul_shiftPerm_swap_top (A p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (matMul (shiftPermMat p q) A (p + q) (p + q) N) zero zero q N)
      (subMat A p zero q N) q N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_subMat, subst_matMul, subst_shiftPermMat]
  ipra_scope [i, j] _ _ shifting [A, p, q, N]
  have bound := lt_congr (.eqRefl _) (add_comm q' p') (lt_of_lt_of_le hi (le_add_right q' p'))
  refine rationalEq_of_lookups (subMat_zero_at _ _ _ _ _ hi hj)
    ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans (cell_congr (.eqRefl _) (.eqRefl _) (zero_add _))) ?_
  exact rationalEq_trans (matMul_shiftPerm_left A' p' q' N' i j bound hj)
    (rationalEq_of_eq (cell_congr (.eqRefl _) (shiftPermIdx_lt p' q' i hi) (.eqRefl _)))

theorem matMul_shiftPerm_swap_bot (A p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (matMul (shiftPermMat p q) A (p + q) (p + q) N) q zero p N)
      (subMat A zero zero p N) p N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_subMat, subst_matMul, subst_shiftPermMat]
  ipra_scope [i, j] _ _ shifting [A, p, q, N]
  have bound := lt_congr (.eqRefl _) (add_comm q' p') (Order.add_lt_add_left q' hi)
  refine rationalEq_of_lookups ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans
    (cell_congr (.eqRefl _) (.eqRefl _) (zero_add _))) (subMat_zero_at _ _ _ _ _ hi hj) ?_
  exact rationalEq_trans (matMul_shiftPerm_left A' p' q' N' (q' + i) j bound hj)
    (rationalEq_of_eq (cell_congr (.eqRefl _) ((shiftPermIdx_ge p' q' (q' + i)
      (le_add_right q' i)).eqTrans (add_monus' i q')) (.eqRefl _)))

theorem matEq_shiftPerm_vcat (A B p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (shiftPermMat p q) (vcatMat A B p q N) (p + q) (p + q) N)
      (vcatMat B A q p N) (q + p) N := by
  let X := vcatMat A B p q N
  exact matEq_trans (matEq_vcat_subMat _ q p N) (matEq_vcatMat
    (matEq_trans (matMul_shiftPerm_swap_top X p q N) (matEq_subMat_vcat_bot A B p q N))
    (matEq_trans (matMul_shiftPerm_swap_bot X p q N) (matEq_subMat_vcat_top A B p q N)))

/-- Matrix addition distributes over horizontal concatenation. -/
theorem matEq_matAdd_hcat (A1 A2 B1 B2 M u c : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (hcatMat A1 A2 M u c) (hcatMat B1 B2 M u c) M (u + c))
      (hcatMat (matAdd A1 B1 M u) (matAdd A2 B2 M c) M u c) M (u + c) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_matAdd, subst_hcatMat]
  ipra_scope [_, j] _ _ shifting [u]
  refine rationalEq_of_eq ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans ?_)
  ipra_cases (lt_or_le j u') as [leftCol, rightCol] with [hi, hj]
  · refine (add_congr (hcatMat_left _ _ _ _ _ _ _ hi leftCol)
      (hcatMat_left _ _ _ _ _ _ _ hi leftCol)).eqTrans ?_
    exact ((hcatMat_left _ _ _ _ _ _ _ hi leftCol).eqTrans
      (matAdd_at _ _ _ _ _ _ hi leftCol)).eqSymm
  · refine (add_congr (hcatMat_right _ _ _ _ _ _ _ hi rightCol hj)
      (hcatMat_right _ _ _ _ _ _ _ hi rightCol hj)).eqTrans ?_
    exact ((hcatMat_right _ _ _ _ _ _ _ hi rightCol hj).eqTrans
      (matAdd_at _ _ _ _ _ _ hi (Order.monus_lt_of_le_of_lt_add rightCol hj))).eqSymm

theorem matEq_eq_matNeg_of_matAdd_zero {A B M N : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matAdd A B M N) (zeroMat M N) M N) :
    Γ ⊢[PRAAx] matEq A (matNeg B M N) M N := by
  exact ipra_chain matEq_trans [matEq_symm (matAdd_zero_right A M N),
    matEq_symm (matAdd_congr_matEq (matEq_refl A M N) (matAdd_neg_cancel B M N)),
    matEq_symm (matAdd_assoc A B (matNeg B M N) M N),
    matAdd_congr_matEq h (matEq_refl (matNeg B M N) M N), matAdd_zero_left (matNeg B M N) M N]

#print axioms subMat_congr_args
#print axioms integralRect_subMat
#print axioms integralRect_splitRows
#print axioms integralRect_splitCols
#print axioms integralRect_splitCols3
#print axioms matEq_subMat
#print axioms subMat_zeroMat_code
#print axioms subMat_matAdd_code
#print axioms subMat_matNeg_code
#print axioms subMat_scaleMat_code
#print axioms subMat_identityMat_code
#print axioms matEq_nested_subMat
#print axioms matEq_subMat_vcat_top
#print axioms matEq_subMat_vcat_bot
#print axioms matEq_subMat_hcat_left
#print axioms matEq_subMat_hcat_right
#print axioms matEq_subMat_hcat_left_gen
#print axioms matEq_subMat_hcat_right_gen
#print axioms matEq_matAdd_hcat
#print axioms matEq_vcat_subMat
#print axioms matEq_hcat_subMat
#print axioms matMul_subMat_rows
#print axioms matMul_subMat_cols
#print axioms matEq_blockLowerTri_of_subMat_zero
#print axioms matEq_blockUpperTri_of_subMat_zero
#print axioms matEq_identityMat_blockDiag
#print axioms matEq_eq_matNeg_of_matAdd_zero
#print axioms matEq_bot_of_zeroRowsFrom
#print axioms matMul_shiftPerm_swap_top
#print axioms matMul_shiftPerm_swap_bot
#print axioms matEq_shiftPerm_vcat

end LeanProofs.IPRA.Analysis.RationalLocalDefect
