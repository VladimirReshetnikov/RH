import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalGramBridge
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentations
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.Foundations.SignedNetBudget

/-!
# Worked Two-Prime & Unsupported Denominator-Prime Local-Row Trial (`rh_order.tex` §2.3.1)

Formalizes in embedded iPRA (`Prf PRAAx`), outside `GRH/`, the worked multi-prime rational
matrix and local-row recomputation integration test of `sections/rh_order.tex` line 166,
together with reusable explicit small-matrix constructors (`mat1x1`, `mat1x2`, `mat2x1`,
`mat2x2`) and `1`- and `2`-column `matMul` cell laws:

1. **Fixed Matrix `B₀ = ((6, 1/7), (3, 2/7))` and Identity Metric `H₀ = I₂`**:
   - Proves via unit-lower × upper-triangular LU factorization
     `B₀ ≡ ((1, 0), (1/2, 1)) · ((6, 1/7), (0, 3/14))` that `det(B₀) = 9/7` (`nonzero`)
     and `Q₀ = det(B₀ᵀ H₀ B₀) = 81/49` (`nonzero`).
   - Computes exact `p`-adic valuations across primes `p ∈ {2, 3, 5, 7}`:
     `v_3(det B₀) = 2`, `v_3(Q₀) = 4`, `v_2(Q₀) = v_5(Q₀) = 0`, and at the unsupported
     denominator prime `p = 7`, `v_7(det B₀) = -1`, `v_7(Q₀) = -2`.

2. **Exact Filtered Determinant Order Bounds (`u = 1` target col `Y₀`, `c = 1` aux col `Z₀`)**:
   - At `p = 3`, menu `T₀ = diag(1, 3)` has `filteredRowCost = 1`,
     `filteredCarryCost (k = 1) = 0`, `filteredStackGain (k = 1) = 0`, and global supremum
     `filteredStackGain k ≤ 0` for every signed `k : ZT n`.
   - Keeping `B₀`, `H₀`, and `Q₀` fixed while adding row `(0, 1)` to `T₀` (`T₁ = vcatMat T₀ (0, 1)`)
     lowers `filteredRowCost` from `1` to `0`, keeps `filteredCarryCost (k = 1) = 0`,
     strictly improves the filtered determinant order lower bound `filteredStackGain (k = 1)`
     from `0` to `1` (global supremum `filteredStackGain k ≤ 1` for all `k : ZT n`, while the
     true determinant order remains `v_3(det B₀) = 2`), and improves the certified Gram floor
     from `0 ≤ 4` to `2 ≤ 4`.
   - At the unsupported denominator prime `p = 7`, proves that a zero stack `(0, 0, 0, 0)`
     violates the Gram floor (`0 ≤ -2` is refuted), whereas the trivial identity menu `I₂` has
     `filteredRowCost 7 I₂ Z₀ 2 2 1 = 1` (attained by `D₇ = ((2, -1), (0, 7))`),
     `filteredCarryCost (k = 0) = 0`, and `filteredStackGain (k = 0) = -1`, meeting
     `v_7(Q₀) = -2` sharply with defect `δ_7 = 0`.

3. **Full Prime-Range Schedule Recomputation (`p < 8`, Including `p = 3` and `p = 7`)**:
   - Constructs `scheduleBeforeZB` (using `T₀` at `p = 3` and the filtered `I₂` stack at `p = 7`)
     and `scheduleAfterZB` (changing only the `p = 3` row menu to `T₁`), proves that the
     principal inequality and `valuationFee ≤ stackFee` hold at every prime `p < 8`, and
     evaluates the signed weighted sums over `p < 8`: `p = 7` contributes `+2 H S w_7`, while
     enlarging the `p = 3` menu reduces the total weighted sum by `2 H S w_3`
     (`zlt W_after W_before` for `1 ≤ H, 1 ≤ S, 1 ≤ w_3`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalTwoPrimeRowTrial

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_unique val_one not_dvd_one)
open LeanProofs.IPRA.Foundations.BoundedDecision (cases_num)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le num_lt num_mul not_dvd_num prime_num
  shift_num subst_num)
open LeanProofs.IPRA.Foundations.SignedPriceAccounting (zlt)
open LeanProofs.IPRA.Foundations.SignedNetBudget (valuationFee stackFee valuation_fee_le_stack
  weightedNatZB)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalFiniteSum (sum_zero sum_succ)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at
  scalar_dot_zero scalar_dot_succ)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticDivision (qzero_add qadd_congr qmul_congr)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalGaussianEmbedding (scalarZero scalarOne embed embed_eq_iff embed_congr
  embed_add embed_multiply embed_canonical)
open RationalAlgebra (positive_product)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add multiply represents value_equality)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value determinant_transpose)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_normalize
  denominator_valuation_zero)
open RationalDivision (rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_of_eq
  rationalEq_multiply_congr add_rationalEq_congr multiply_one_left)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalPrimeValuation (nonzero value ratio value_ratio value_of_representation congr_value
  value_multiply)
open RationalPrimeValuationOrder (zle_refl zle_congr nonzero_of_rationalEq)
open RationalRepresentations (represents_add represents_multiply)
open RationalScalarDeterminantGaussianEmbedding (determinant product_zero product_succ)
open RationalTriangularDeterminant (upperTriangular upperTriangularRow lowerTriangular
  lowerTriangularRow diagCellBody diagonalProduct upper_triangular_determinant
  lower_triangular_determinant subst_upperTriangularRow subst_lowerTriangularRow)
open RationalMatrixAlgebra (condVal condVal_one condVal_zero condVal_congr subst_condVal
  isEq isEq_of_eq isEq_of_ne isEq_congr subst_isEq cell_congr
  matEq matEq_intro matEq_at matEq_symm matEq_trans
  matMul matMul_congr_left matMul_congr_right matMul_assoc matMul_id_left matMul_id_right
  matMul_cell_embedding wellFormedRect_matMul
  integralRect integralRect_intro integralRect_at integralRect_congr_matEq integralRect_matMul
  integralRect_identityMat integral_congr
  identityMat identityMat_diag identityMat_off determinant_congr_matEq determinant_matMul
  determinant_identityMat)
open RationalBlockMatrices (subMat subMat_at hcatMat integralRect_hcatMat vcatMat vcatMat_top
  vcatMat_bot integralRect_vcatMat)
open RationalLocalInversion (scaleMat scaleMat_at scaleMat_mul_left scaleMat_mul_right
  integralRect_scaleMat wellFormedRect_scaleMat)
open RationalLocalLattice (hasFullColRank filteredRowCost filteredRowBasisCoord filteredRowBasis
  filteredRowBasisCoord_integral filteredRowBasis_eq_coord_T filteredRowBasis_clears_aux
  filteredRowBasis_universal_factor filteredRowCost_eq_of_basis integralRect_subMat_zero
  matMul_hcat_right)
open RationalLocalOptimalCarry (optCarryCost optCarryCost_optimal filteredCarryMat filteredCarryCost
  filteredCarryCost_le_optCarryCost filteredStackGain optCarryMat_det_val optCarryMat_clears)
open RationalLocalGramBridge (gram_floor_of_filtered_gain)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (LeanProofs.IPRA.Q.mk _ t)

private theorem rationalEq_add_congr {a b c d : PTm n}
    (h1 : Γ ⊢[PRAAx] rationalEq a b) (h2 : Γ ⊢[PRAAx] rationalEq c d) :
    Γ ⊢[PRAAx] rationalEq (add a c) (add b d) :=
  rationalEq_of_eq (add_rationalEq_congr h1 h2)

/-! ## Section 1: Fast Certified Fraction Helpers & Small Matrix Constructors -/

/-- Canonical rational fraction `a / D` from signed numerator `a : ZT n` and denominator `D : PTm n`. -/
def qfrac (a : ZT n) (D : PTm n) : PTm n :=
  normalize a D

/-- Positive natural fraction `A / D`. -/
def nfrac (A D : PTm n) : PTm n :=
  normalize (ZT.ofNat A) D

/-- Closed signed numeral in `ZT n` (`zOfInt (k : ℤ) = ZT.ofNat (num k)` definitionally). -/
def zOfInt : ℤ → ZT n
  | Int.ofNat k => ZT.ofNat (num k)
  | Int.negSucc k => - ZT.ofNat (num (k + 1))

@[simp] private theorem subst_zOfInt {m : ℕ} (σ : Fin n → PTm m) (z : ℤ) :
    ZT.subst σ (zOfInt z) = zOfInt z := by
  cases z with
  | ofNat k => simp only [zOfInt, ZT.subst_ofNat, subst_num]
  | negSucc k => simp only [zOfInt, ZT.subst_neg, ZT.subst_ofNat, subst_num]

@[simp] private theorem subst_qfrac_int {m : ℕ} (σ : Fin n → PTm m) (z : ℤ) (d : ℕ) :
    Syn.subst σ (qfrac (zOfInt z) (num d)) = qfrac (zOfInt z) (num d) := by
  simp only [qfrac, subst_normalize, subst_zOfInt, subst_num]

@[simp] private theorem subst_nfrac_num {m : ℕ} (σ : Fin n → PTm m) (a d : ℕ) :
    Syn.subst σ (nfrac (num a) (num d)) = nfrac (num a) (num d) := by
  simp only [nfrac, subst_normalize, ZT.subst_ofNat, subst_num]

private theorem toZ_ofNat_num (k : ℕ) :
    ZT.toZ Γ (ZT.ofNat (num k)) = (k : Groth (LeanProofs.IPRA.Q Γ)) := by
  induction k with
  | zero =>
    simp only [num, ZT.ofNat, ZT.toZ, LeanProofs.IPRA.Q.mk_zero, map_zero, Nat.cast_zero, sub_self]
  | succ k ih =>
    have h1 : ZT.toZ Γ (ZT.ofNat (num (k + 1))) = ZT.toZ Γ (ZT.ofNat (num k)) + 1 := by
      simp only [num, ZT.ofNat, ZT.toZ, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
        map_add, map_one, map_zero]
      ring
    rw [h1, ih, Nat.cast_add, Nat.cast_one]

private theorem toZ_zOfInt (z : ℤ) :
    ZT.toZ Γ (zOfInt z) = (z : Groth (LeanProofs.IPRA.Q Γ)) := by
  cases z with
  | ofNat k =>
    simp only [zOfInt, toZ_ofNat_num, Int.ofNat_eq_natCast, Int.cast_natCast]
  | negSucc k =>
    simp only [zOfInt, ZT.toZ_neg, toZ_ofNat_num, Int.cast_negSucc]

private theorem rationalEq_of_represents {c d : PTm n} {a b : ZT n} {A B : PTm n}
    (hc : Γ ⊢[PRAAx] represents c a A) (hd : Γ ⊢[PRAAx] represents d b B)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (heq : Γ ⊢[PRAAx] ZT.eq (a * ZT.ofNat B) (b * ZT.ofNat A)) :
    Γ ⊢[PRAAx] rationalEq c d := by
  apply value_equality
  apply DiophantineNumberTheory.MinkowskiCenters.integer_cancel (A * B) _ _
    (positive_product hA hB)
  apply ZT.derive
  have ec := ZT.toZ_eq hc
  have ed := ZT.toZ_eq hd
  have ee := ZT.toZ_eq heq
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul] at ec ed ee ⊢
  linear_combination
    - 𝔞(B) * 𝔞(RationalSupMetric.denominatorOf d) * ec
    + 𝔞(A) * 𝔞(RationalSupMetric.denominatorOf c) * ed
    + 𝔞(RationalSupMetric.denominatorOf c) * 𝔞(RationalSupMetric.denominatorOf d) * ee

private theorem rep_qfrac_int (z : ℤ) (d : ℕ) (hd : 1 ≤ d) :
    Γ ⊢[PRAAx] represents (qfrac (zOfInt z) (num d)) (zOfInt z) (num d) :=
  normalize_preserves_value (zOfInt z) (num d) (num_le hd)

private theorem groth_num (k : ℕ) :
    Groth.ι (LeanProofs.IPRA.Q.mk Γ (num k)) = (k : Groth (LeanProofs.IPRA.Q Γ)) := by
  have h := toZ_ofNat_num (Γ := Γ) k
  simpa only [ZT.toZ_ofNat] using h

/-- O(1) rational product evaluator on integer fractions `qfrac (zOfInt z) (num d)`. -/
private theorem qfrac_mul_eq (a1 a2 a3 : ℤ) (d1 d2 d3 : ℕ)
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3)
    (h : (a1 * a2) * (d3 : ℤ) = a3 * ((d1 : ℤ) * (d2 : ℤ))) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (qfrac (zOfInt a1) (num d1)) (qfrac (zOfInt a2) (num d2)))
      (qfrac (zOfInt a3) (num d3)) := by
  refine rationalEq_of_represents
    (represents_multiply _ _ _ _ _ _ (rep_qfrac_int a1 d1 hd1) (rep_qfrac_int a2 d2 hd2))
    (rep_qfrac_int a3 d3 hd3)
    (positive_product (num_le hd1) (num_le hd2)) (num_le hd3) (ZT.derive ?_)
  have hCast := congrArg (fun z : ℤ => (z : Groth (LeanProofs.IPRA.Q Γ))) h
  simp only [Int.cast_mul, Int.cast_natCast] at hCast
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul, toZ_zOfInt, groth_num]
  exact hCast

/-- O(1) `2`-term rational dot-product evaluator `(a1/d1)*(b1/e1) + (a2/d2)*(b2/e2) = a3/d3`. -/
private theorem qfrac_dot2_eq (a1 b1 a2 b2 a3 : ℤ) (d1 e1 d2 e2 d3 : ℕ)
    (hd1 : 1 ≤ d1) (he1 : 1 ≤ e1) (hd2 : 1 ≤ d2) (he2 : 1 ≤ e2) (hd3 : 1 ≤ d3)
    (h : ((a1 * b1) * ((d2 : ℤ) * e2) + (a2 * b2) * ((d1 : ℤ) * e1)) * d3 =
         a3 * (((d1 : ℤ) * e1) * ((d2 : ℤ) * e2))) :
    Γ ⊢[PRAAx] rationalEq
      (add (multiply (qfrac (zOfInt a1) (num d1)) (qfrac (zOfInt b1) (num e1)))
           (multiply (qfrac (zOfInt a2) (num d2)) (qfrac (zOfInt b2) (num e2))))
      (qfrac (zOfInt a3) (num d3)) := by
  refine rationalEq_of_represents
    (represents_add _ _ _ _ _ _
      (represents_multiply _ _ _ _ _ _ (rep_qfrac_int a1 d1 hd1) (rep_qfrac_int b1 e1 he1))
      (represents_multiply _ _ _ _ _ _ (rep_qfrac_int a2 d2 hd2) (rep_qfrac_int b2 e2 he2)))
    (rep_qfrac_int a3 d3 hd3)
    (positive_product (positive_product (num_le hd1) (num_le he1))
      (positive_product (num_le hd2) (num_le he2)))
    (num_le hd3) (ZT.derive ?_)
  have hCast := congrArg (fun z : ℤ => (z : Groth (LeanProofs.IPRA.Q Γ))) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hCast
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul,
    toZ_zOfInt, groth_num]
  exact hCast

private theorem one_add_one : Γ ⊢[PRAAx] (one : PTm n) + one ≐ two := by
  apply deriveNat; ipra_simps; ring

private theorem two_add_one : Γ ⊢[PRAAx] (two : PTm n) + one ≐ num 3 := by
  apply deriveNat; ipra_simps; ring

private theorem num_ne {a b : ℕ} (h : a ≠ b) : Γ ⊢[PRAAx] neg ((num a : PTm n) ≐ num b) := by
  refine .impI ?_
  by_cases hab : a < b
  · exact lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0.eqSymm (num_lt hab))
  · exact lt_irrefl _ _ (lt_congr Prf.hyp0.eqSymm (.eqRefl _) (num_lt (a := b) (b := a) (by omega)))

private theorem val_num_eq (p a k m : ℕ) (hp : Γ ⊢[PRAAx] prime (num p))
    (hpow : a = p ^ k * m) (hm1 : 1 ≤ m) (hnd : m % p ≠ 0) :
    Γ ⊢[PRAAx] val (num p) (num a) ≐ num k := by
  have hp2 : Γ ⊢[PRAAx] le two (num p) := hp.andE₁
  by_cases hp2_nat : 2 ≤ p
  · have hpwEq : Γ ⊢[PRAAx] pw (num p) (num k) * num m ≐ num a := by
      have hm := num_mul (Γ := Γ) (p ^ k) m
      rw [← hpow] at hm
      exact (congrMul (pw_numeral p k) (.eqRefl (num m))).eqTrans hm
    have ha_pos : 1 ≤ a := by
      rw [hpow]
      exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hpos : Γ ⊢[PRAAx] num a ≐ succ (pred (num a)) :=
      Common.pos_of_one_le (num_le (a := 1) (b := a) ha_pos)
    have hnotDvd : Γ ⊢[PRAAx] neg (dvd (num p) (num m)) := by
      refine .impI ?_
      exact not_dvd_num m p (by omega) hnd (.eqRefl (num p)) Prf.hyp0
    exact val_unique hp2 hpos hpwEq.eqSymm hnotDvd
  · exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt hp2 (num_lt (a := p) (b := 2) (by omega))))

private theorem value_nfrac (p A D kA kD mA mD : ℕ) (hp : Γ ⊢[PRAAx] prime (num p))
    (hA1 : 1 ≤ A) (hD1 : 1 ≤ D)
    (hApow : A = p ^ kA * mA) (hmA1 : 1 ≤ mA) (hndA : mA % p ≠ 0)
    (hDpow : D = p ^ kD * mD) (hmD1 : 1 ≤ mD) (hndD : mD % p ≠ 0) :
    Γ ⊢[PRAAx] nonzero (nfrac (num A) (num D)) ⋏
      ZT.eq (value (num p) (nfrac (num A) (num D))) (⟨num kA, num kD⟩ : ZT n) := by
  have ha : Γ ⊢[PRAAx] le one (zabs (ZT.ofNat (num A))) :=
    le_congr (.eqRefl one) (zabs_ofNat (num A)).eqSymm (num_le hA1)
  have hd : Γ ⊢[PRAAx] le one (num D) := num_le hD1
  have hrep := value_of_representation (num p) (nfrac (num A) (num D)) (num D)
    (ZT.ofNat (num A)) hp ha hd (normalize_preserves_value (ZT.ofNat (num A)) (num D) hd)
  have hvA : Γ ⊢[PRAAx] val (num p) (zabs (ZT.ofNat (num A))) ≐ num kA :=
    (val_congr (num p) (zabs_ofNat (num A))).eqTrans (val_num_eq p A kA mA hp hApow hmA1 hndA)
  have hvD : Γ ⊢[PRAAx] val (num p) (num D) ≐ num kD :=
    val_num_eq p D kD mD hp hDpow hmD1 hndD
  have hEq : Γ ⊢[PRAAx] ZT.eq (⟨val (num p) (zabs (ZT.ofNat (num A))), val (num p) (num D)⟩ : ZT n)
      (⟨num kA, num kD⟩ : ZT n) := ZT.eq_of_parts hvA hvD
  exact .andI hrep.andE₁ (ZT.derive ((ZT.toZ_eq hrep.andE₂).trans (ZT.toZ_eq hEq)))

private theorem integral_qfrac_num (p D : ℕ) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime (num p)) (hD1 : 1 ≤ D) (hnd : D % p ≠ 0) :
    Γ ⊢[PRAAx] integral (num p) (qfrac a (num D)) := by
  by_cases hp2_nat : 2 ≤ p
  · refine integral_normalize (num p) (num D) a hp (num_le hD1) (.impI ?_)
    exact not_dvd_num D p (by omega) hnd (.eqRefl (num p)) Prf.hyp0
  · exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt hp.andE₁ (num_lt (a := p) (b := 2) (by omega))))

/-- Explicit `1 × 1` rational matrix `(a00)`. -/
def mat1x1 (a00 : PTm n) : PTm n :=
  table (var 2) one one a00

theorem mat1x1_at (a00 i j : PTm n) (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (mat1x1 a00) i j ≐ a00 :=
  table_lookup (var 2) one one a00 i j hi hj

/-- Explicit `1 × 2` rational row matrix `(a00, a01)`. -/
private def mat1x2Body : PTm 3 :=
  condVal (isEq (var 1) zero) (fstT (var 2)) (sndT (var 2))

def mat1x2 (a00 a01 : PTm n) : PTm n :=
  table mat1x2Body one two (pairT a00 a01)

ipra_subst mat1x2 [subst_table, subst_pairT, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem mat1x2_at (a00 a01 i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell (mat1x2 a00 a01) i j ≐ condVal (isEq j zero) a00 a01 := by
  refine (table_lookup mat1x2Body one two (pairT a00 a01) i j hi hj).eqTrans ?_
  simp only [mat1x2Body, inst3, subst_condVal, subst_isEq, subst_fstT, subst_sndT,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  exact condVal_congr (.eqRefl _) (fst_pair a00 a01) (snd_pair a00 a01)

/-- Explicit `2 × 1` rational column matrix `((a00), (a10))`. -/
private def mat2x1Body : PTm 3 :=
  condVal (isEq (var 0) zero) (fstT (var 2)) (sndT (var 2))

def mat2x1 (a00 a10 : PTm n) : PTm n :=
  table mat2x1Body two one (pairT a00 a10)

theorem mat2x1_at (a00 a10 i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (mat2x1 a00 a10) i j ≐ condVal (isEq i zero) a00 a10 := by
  refine (table_lookup mat2x1Body two one (pairT a00 a10) i j hi hj).eqTrans ?_
  simp only [mat2x1Body, inst3, subst_condVal, subst_isEq, subst_fstT, subst_sndT,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  exact condVal_congr (.eqRefl _) (fst_pair a00 a10) (snd_pair a00 a10)

/-- Explicit `2 × 2` rational matrix `((a00, a01), (a10, a11))` by rows. -/
private def mat2x2Body : PTm 3 :=
  condVal (isEq (var 0) zero)
    (condVal (isEq (var 1) zero) (fstT (fstT (var 2))) (sndT (fstT (var 2))))
    (condVal (isEq (var 1) zero) (fstT (sndT (var 2))) (sndT (sndT (var 2))))

def mat2x2 (a00 a01 a10 a11 : PTm n) : PTm n :=
  table mat2x2Body two two (pairT (pairT a00 a01) (pairT a10 a11))

ipra_subst mat2x2 [subst_table, subst_pairT, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem mat2x2_at (a00 a01 a10 a11 i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell (mat2x2 a00 a01 a10 a11) i j ≐
      condVal (isEq i zero)
        (condVal (isEq j zero) a00 a01)
        (condVal (isEq j zero) a10 a11) := by
  refine (table_lookup mat2x2Body two two (pairT (pairT a00 a01) (pairT a10 a11)) i j hi hj).eqTrans ?_
  simp only [mat2x2Body, inst3, subst_condVal, subst_isEq, subst_fstT, subst_sndT,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  have r0 := fst_pair (Γ := Γ) (pairT a00 a01) (pairT a10 a11)
  have r1 := snd_pair (Γ := Γ) (pairT a00 a01) (pairT a10 a11)
  exact condVal_congr (.eqRefl _)
    (condVal_congr (.eqRefl _) ((congrFst r0).eqTrans (fst_pair a00 a01))
      ((congrSnd r0).eqTrans (snd_pair a00 a01)))
    (condVal_congr (.eqRefl _) ((congrFst r1).eqTrans (fst_pair a10 a11))
      ((congrSnd r1).eqTrans (snd_pair a10 a11)))

theorem mat2x2_00 (a00 a01 a10 a11 : PTm n) :
    Γ ⊢[PRAAx] cell (mat2x2 a00 a01 a10 a11) zero zero ≐ a00 :=
  (mat2x2_at a00 a01 a10 a11 zero zero (num_lt (a := 0) (b := 2) (by decide))
    (num_lt (a := 0) (b := 2) (by decide))).eqTrans
    ((condVal_one (isEq_of_eq (.eqRefl zero))).eqTrans (condVal_one (isEq_of_eq (.eqRefl zero))))

theorem mat2x2_01 (a00 a01 a10 a11 : PTm n) :
    Γ ⊢[PRAAx] cell (mat2x2 a00 a01 a10 a11) zero one ≐ a01 :=
  (mat2x2_at a00 a01 a10 a11 zero one (num_lt (a := 0) (b := 2) (by decide))
    (num_lt (a := 1) (b := 2) (by decide))).eqTrans
    ((condVal_one (isEq_of_eq (.eqRefl zero))).eqTrans
      (condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide)))))

theorem mat2x2_10 (a00 a01 a10 a11 : PTm n) :
    Γ ⊢[PRAAx] cell (mat2x2 a00 a01 a10 a11) one zero ≐ a10 :=
  (mat2x2_at a00 a01 a10 a11 one zero (num_lt (a := 1) (b := 2) (by decide))
    (num_lt (a := 0) (b := 2) (by decide))).eqTrans
    ((condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide)))).eqTrans
      (condVal_one (isEq_of_eq (.eqRefl zero))))

theorem mat2x2_11 (a00 a01 a10 a11 : PTm n) :
    Γ ⊢[PRAAx] cell (mat2x2 a00 a01 a10 a11) one one ≐ a11 :=
  (mat2x2_at a00 a01 a10 a11 one one (num_lt (a := 1) (b := 2) (by decide))
    (num_lt (a := 1) (b := 2) (by decide))).eqTrans
    ((condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide)))).eqTrans
      (condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide)))))

theorem integralRect_mat2x2 (p a00 a01 a10 a11 : PTm n)
    (h00 : Γ ⊢[PRAAx] integral p a00) (h01 : Γ ⊢[PRAAx] integral p a01)
    (h10 : Γ ⊢[PRAAx] integral p a10) (h11 : Γ ⊢[PRAAx] integral p a11) :
    Γ ⊢[PRAAx] integralRect p (mat2x2 a00 a01 a10 a11) two two := by
  refine integralRect_intro p (mat2x2 a00 a01 a10 a11) two two ?_
  let s2 (t : PTm n) := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) t)
  let Δ := lt (var 0) two :: lt (var 1) two :: Γ.map (Fm.shift ∘ Fm.shift)
  have p00 : Δ ⊢[PRAAx] integral (s2 p) (s2 a00) := by
    simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_integral, Syn.shift] using
      h00.shift.shift.wk.wk
  have p01 : Δ ⊢[PRAAx] integral (s2 p) (s2 a01) := by
    simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_integral, Syn.shift] using
      h01.shift.shift.wk.wk
  have p10 : Δ ⊢[PRAAx] integral (s2 p) (s2 a10) := by
    simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_integral, Syn.shift] using
      h10.shift.shift.wk.wk
  have p11 : Δ ⊢[PRAAx] integral (s2 p) (s2 a11) := by
    simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_integral, Syn.shift] using
      h11.shift.shift.wk.wk
  have hiLe : Δ ⊢[PRAAx] le (var 1) (num 1) := Order.le_of_lt_succ Prf.hyp1
  have hjLe : Δ ⊢[PRAAx] le (var 0) (num 1) := Order.le_of_lt_succ Prf.hyp0
  have hGoal : Δ ⊢[PRAAx] integral (s2 p)
      (cell (mat2x2 (s2 a00) (s2 a01) (s2 a10) (s2 a11)) (var 1) (var 0)) := by
    refine cases_num 1 hiLe (fun ri hri => .impI ?_)
    refine cases_num 1 hjLe.wk (fun cj hcj => .impI ?_)
    have hc : (var 0 ≐ num cj) :: (var 1 ≐ num ri) :: Δ ⊢[PRAAx]
        cell (mat2x2 (s2 a00) (s2 a01) (s2 a10) (s2 a11)) (var 1) (var 0) ≐
          cell (mat2x2 (s2 a00) (s2 a01) (s2 a10) (s2 a11)) (num ri) (num cj) :=
      cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hri with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcj with rfl | rfl
    · exact integral_congr (.eqRefl _) (hc.eqTrans (mat2x2_00 _ _ _ _)).eqSymm p00.wk.wk
    · exact integral_congr (.eqRefl _) (hc.eqTrans (mat2x2_01 _ _ _ _)).eqSymm p01.wk.wk
    · exact integral_congr (.eqRefl _) (hc.eqTrans (mat2x2_10 _ _ _ _)).eqSymm p10.wk.wk
    · exact integral_congr (.eqRefl _) (hc.eqTrans (mat2x2_11 _ _ _ _)).eqSymm p11.wk.wk
  simpa only [Δ, s2, Syn.shift, subst_mat2x2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hGoal

theorem integralRect_mat1x2 (p a00 a01 : PTm n)
    (h00 : Γ ⊢[PRAAx] integral p a00) (h01 : Γ ⊢[PRAAx] integral p a01) :
    Γ ⊢[PRAAx] integralRect p (mat1x2 a00 a01) one two := by
  refine integralRect_intro p (mat1x2 a00 a01) one two ?_
  let s2 (t : PTm n) := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) t)
  let Δ := lt (var 0) two :: lt (var 1) one :: Γ.map (Fm.shift ∘ Fm.shift)
  have p00 : Δ ⊢[PRAAx] integral (s2 p) (s2 a00) := by
    simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_integral, Syn.shift] using
      h00.shift.shift.wk.wk
  have p01 : Δ ⊢[PRAAx] integral (s2 p) (s2 a01) := by
    simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_integral, Syn.shift] using
      h01.shift.shift.wk.wk
  have hL := mat1x2_at (Γ := Δ) (s2 a00) (s2 a01) (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hjLe : Δ ⊢[PRAAx] le (var 0) (num 1) := Order.le_of_lt_succ Prf.hyp0
  have hGoal : Δ ⊢[PRAAx] integral (s2 p) (cell (mat1x2 (s2 a00) (s2 a01)) (var 1) (var 0)) := by
    refine cases_num 1 hjLe (fun cj hcj => .impI ?_)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcj with rfl | rfl
    · exact integral_congr (.eqRefl _) (hL.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0))).eqSymm p00.wk
    · have hne : (var 0 ≐ one) :: Δ ⊢[PRAAx] neg (var 0 ≐ zero) :=
        .impI ((num_ne (a := 1) (b := 0) (by decide)).impE (Prf.hyp1.eqSymm.eqTrans Prf.hyp0))
      exact integral_congr (.eqRefl _) (hL.wk.eqTrans (condVal_zero (isEq_of_ne hne))).eqSymm p01.wk
  simpa only [Δ, s2, Syn.shift, subst_mat1x2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hGoal

/-- Explicit `1`-column matrix product cell formula. -/
theorem matMul_cell_one (A B M K i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M one K) i j)
      (multiply (cell A i zero) (cell B zero j)) := by
  let X := matrix A M one
  let Y := matrix B one K
  let t0 := multiply (cell A i zero) (cell B zero j)
  have h0lt : Γ ⊢[PRAAx] lt zero one := num_lt (a := 0) (b := 1) (by decide)
  have hEmb := matMul_cell_embedding A B M one K i j hi hj
  have hTerm0 : Γ ⊢[PRAAx] qmul (cell X i zero) (cell Y zero j) ≐ embed t0 :=
    (qmul_congr (matrix_lookup A M one i zero hi h0lt)
      (matrix_lookup B one K zero j h0lt hj)).eqTrans
      (embed_multiply (cell A i zero) (cell B zero j)).eqSymm
  have hSum : Γ ⊢[PRAAx] scalarDot X Y one i j ≐ embed t0 :=
    (scalar_dot_succ X Y zero i j).eqTrans
      ((qadd_congr (scalar_dot_zero X Y i j) hTerm0).eqTrans
        (qzero_add (embed t0) (embed_canonical t0)))
  exact (embed_eq_iff (cell (matMul A B M one K) i j) t0).iffMp (hEmb.eqTrans hSum)

/-- Explicit `2`-column matrix product cell formula. -/
theorem matMul_cell_two (A B M K i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M two K) i j)
      (add (multiply (cell A i zero) (cell B zero j))
        (multiply (cell A i one) (cell B one j))) := by
  let X := matrix A M two
  let Y := matrix B two K
  let t0 := multiply (cell A i zero) (cell B zero j)
  let t1 := multiply (cell A i one) (cell B one j)
  have h0lt : Γ ⊢[PRAAx] lt zero two := num_lt (a := 0) (b := 2) (by decide)
  have h1lt : Γ ⊢[PRAAx] lt one two := num_lt (a := 1) (b := 2) (by decide)
  have hEmb := matMul_cell_embedding A B M two K i j hi hj
  have hTerm0 : Γ ⊢[PRAAx] qmul (cell X i zero) (cell Y zero j) ≐ embed t0 :=
    (qmul_congr (matrix_lookup A M two i zero hi h0lt)
      (matrix_lookup B two K zero j h0lt hj)).eqTrans
      (embed_multiply (cell A i zero) (cell B zero j)).eqSymm
  have hTerm1 : Γ ⊢[PRAAx] qmul (cell X i one) (cell Y one j) ≐ embed t1 :=
    (qmul_congr (matrix_lookup A M two i one hi h1lt)
      (matrix_lookup B two K one j h1lt hj)).eqTrans
      (embed_multiply (cell A i one) (cell B one j)).eqSymm
  have hSum1 : Γ ⊢[PRAAx] scalarDot X Y one i j ≐ embed t0 :=
    (scalar_dot_succ X Y zero i j).eqTrans
      ((qadd_congr (scalar_dot_zero X Y i j) hTerm0).eqTrans
        (qzero_add (embed t0) (embed_canonical t0)))
  have hSum2 : Γ ⊢[PRAAx] scalarDot X Y two i j ≐ embed (add t0 t1) :=
    (scalar_dot_succ X Y one i j).eqTrans
      ((qadd_congr hSum1 hTerm1).eqTrans (embed_add t0 t1).eqSymm)
  exact (embed_eq_iff (cell (matMul A B M two K) i j) (add t0 t1)).iffMp (hEmb.eqTrans hSum2)

/-- `matEq` criterion for `2 × 2` matrices from the four cell equalities. -/
theorem matEq_2x2_of_cells (A B : PTm n)
    (h00 : Γ ⊢[PRAAx] rationalEq (cell A zero zero) (cell B zero zero))
    (h01 : Γ ⊢[PRAAx] rationalEq (cell A zero one) (cell B zero one))
    (h10 : Γ ⊢[PRAAx] rationalEq (cell A one zero) (cell B one zero))
    (h11 : Γ ⊢[PRAAx] rationalEq (cell A one one) (cell B one one)) :
    Γ ⊢[PRAAx] matEq A B two two := by
  refine matEq_intro A B two two ?_
  let s2 (t : PTm n) := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) t)
  let Δ := lt (var 0) two :: lt (var 1) two :: Γ.map (Fm.shift ∘ Fm.shift)
  have q00 : Δ ⊢[PRAAx] rationalEq (cell (s2 A) zero zero) (cell (s2 B) zero zero) := by
    simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_rationalEq,
      subst_cell, ConciseIPRA.PTm.subst_zero, Syn.shift] using h00.shift.shift.wk.wk
  have q01 : Δ ⊢[PRAAx] rationalEq (cell (s2 A) zero one) (cell (s2 B) zero one) := by
    simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_rationalEq,
      subst_cell, PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.shift] using h01.shift.shift.wk.wk
  have q10 : Δ ⊢[PRAAx] rationalEq (cell (s2 A) one zero) (cell (s2 B) one zero) := by
    simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_rationalEq,
      subst_cell, PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.shift] using h10.shift.shift.wk.wk
  have q11 : Δ ⊢[PRAAx] rationalEq (cell (s2 A) one one) (cell (s2 B) one one) := by
    simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_rationalEq,
      subst_cell, PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.shift] using h11.shift.shift.wk.wk
  have hiLe : Δ ⊢[PRAAx] le (var 1) (num 1) := Order.le_of_lt_succ Prf.hyp1
  have hjLe : Δ ⊢[PRAAx] le (var 0) (num 1) := Order.le_of_lt_succ Prf.hyp0
  have hGoal : Δ ⊢[PRAAx] rationalEq (cell (s2 A) (var 1) (var 0)) (cell (s2 B) (var 1) (var 0)) := by
    refine cases_num 1 hiLe (fun ri hri => .impI ?_)
    refine cases_num 1 hjLe.wk (fun cj hcj => .impI ?_)
    have cA : (var 0 ≐ num cj) :: (var 1 ≐ num ri) :: Δ ⊢[PRAAx]
        rationalEq (cell (s2 A) (var 1) (var 0)) (cell (s2 A) (num ri) (num cj)) :=
      rationalEq_of_eq (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0)
    have cB : (var 0 ≐ num cj) :: (var 1 ≐ num ri) :: Δ ⊢[PRAAx]
        rationalEq (cell (s2 B) (num ri) (num cj)) (cell (s2 B) (var 1) (var 0)) :=
      rationalEq_of_eq (cell_congr (.eqRefl _) Prf.hyp1.eqSymm Prf.hyp0.eqSymm)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hri with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcj with rfl | rfl
    · exact rationalEq_trans cA (rationalEq_trans q00.wk.wk cB)
    · exact rationalEq_trans cA (rationalEq_trans q01.wk.wk cB)
    · exact rationalEq_trans cA (rationalEq_trans q10.wk.wk cB)
    · exact rationalEq_trans cA (rationalEq_trans q11.wk.wk cB)
  simpa only [Δ, s2, Syn.shift, PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hGoal

/-- `matEq` criterion for `1 × 2` row matrices from the two cell equalities. -/
theorem matEq_1x2_of_cells (A B : PTm n)
    (h00 : Γ ⊢[PRAAx] rationalEq (cell A zero zero) (cell B zero zero))
    (h01 : Γ ⊢[PRAAx] rationalEq (cell A zero one) (cell B zero one)) :
    Γ ⊢[PRAAx] matEq A B one two := by
  refine matEq_intro A B one two ?_
  let s2 (t : PTm n) := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) t)
  let Δ := lt (var 0) two :: lt (var 1) one :: Γ.map (Fm.shift ∘ Fm.shift)
  have q00 : Δ ⊢[PRAAx] rationalEq (cell (s2 A) zero zero) (cell (s2 B) zero zero) := by
    simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_rationalEq,
      subst_cell, ConciseIPRA.PTm.subst_zero, Syn.shift] using h00.shift.shift.wk.wk
  have q01 : Δ ⊢[PRAAx] rationalEq (cell (s2 A) zero one) (cell (s2 B) zero one) := by
    simpa only [Δ, s2, Fm.shift, List.map_map, Function.comp_apply, subst_rationalEq,
      subst_cell, PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.shift] using h01.shift.shift.wk.wk
  have hiLe : Δ ⊢[PRAAx] le (var 1) (num 0) := Order.le_of_lt_succ Prf.hyp1
  have hjLe : Δ ⊢[PRAAx] le (var 0) (num 1) := Order.le_of_lt_succ Prf.hyp0
  have hGoal : Δ ⊢[PRAAx] rationalEq (cell (s2 A) (var 1) (var 0)) (cell (s2 B) (var 1) (var 0)) := by
    refine cases_num 0 hiLe (fun ri hri => .impI ?_)
    have hri0 : ri = 0 := by omega
    subst hri0
    refine cases_num 1 hjLe.wk (fun cj hcj => .impI ?_)
    have cA : (var 0 ≐ num cj) :: (var 1 ≐ zero) :: Δ ⊢[PRAAx]
        rationalEq (cell (s2 A) (var 1) (var 0)) (cell (s2 A) zero (num cj)) :=
      rationalEq_of_eq (cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0)
    have cB : (var 0 ≐ num cj) :: (var 1 ≐ zero) :: Δ ⊢[PRAAx]
        rationalEq (cell (s2 B) zero (num cj)) (cell (s2 B) (var 1) (var 0)) :=
      rationalEq_of_eq (cell_congr (.eqRefl _) Prf.hyp1.eqSymm Prf.hyp0.eqSymm)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcj with rfl | rfl
    · exact rationalEq_trans cA (rationalEq_trans q00.wk.wk cB)
    · exact rationalEq_trans cA (rationalEq_trans q01.wk.wk cB)
  simpa only [Δ, s2, Syn.shift, PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hGoal

/-- Determinant of any `1 × 1` matrix equals its `(0, 0)` cell. -/
theorem determinant_1x1 (A : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant A one) (cell A zero zero) := by
  have hUp : Γ ⊢[PRAAx] upperTriangular A one := by
    unfold upperTriangular upperTriangularRow
    ipra_enter [hr, _hc, hcr] using [subst_upperTriangularRow, subst_rationalEq, subst_cell,
      RationalGaussianEmbedding.subst_scalarZero]
    exact .botE _ (lt_irrefl zero Fm.bot
      (lt_of_le_of_lt (zero_le _) (lt_of_lt_of_le hcr (Order.le_of_lt_succ hr))))
  have hDiagAt : inst2 diagCellBody zero A = cell A zero zero := by
    simp only [diagCellBody, inst2, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have hProd1 : Γ ⊢[PRAAx] diagonalProduct A one ≐ multiply scalarOne (cell A zero zero) := by
    simpa only [diagonalProduct, hDiagAt] using
      (product_succ diagCellBody zero A).eqTrans
        (RationalAlgebra.multiply_congr (product_zero diagCellBody A) (.eqRefl _))
  exact rationalEq_trans (upper_triangular_determinant A one hUp)
    (rationalEq_trans (rationalEq_of_eq hProd1)
      (rationalEq_trans (rationalEq_of_eq (multiply_one_left (cell A zero zero)))
        (RationalDivision.rationalEq_recode (cell A zero zero))))

private theorem diagonalProduct_two (A : PTm n) :
    Γ ⊢[PRAAx] rationalEq (diagonalProduct A two)
      (multiply (cell A zero zero) (cell A one one)) := by
  have h0 : inst2 diagCellBody zero A = cell A zero zero := by
    simp only [diagCellBody, inst2, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have h1 : inst2 diagCellBody one A = cell A one one := by
    simp only [diagCellBody, inst2, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have p1 : Γ ⊢[PRAAx] diagonalProduct A one ≐ multiply scalarOne (cell A zero zero) := by
    simpa only [diagonalProduct, h0] using
      (product_succ diagCellBody zero A).eqTrans
        (RationalAlgebra.multiply_congr (product_zero diagCellBody A) (.eqRefl _))
  have p2 : Γ ⊢[PRAAx] diagonalProduct A two ≐
      multiply (diagonalProduct A one) (cell A one one) := by
    simpa only [diagonalProduct, h1] using product_succ diagCellBody one A
  exact rationalEq_trans (rationalEq_of_eq p2)
    (rationalEq_multiply_congr
      (rationalEq_trans (rationalEq_of_eq p1)
        (rationalEq_trans (rationalEq_of_eq (multiply_one_left (cell A zero zero)))
          (RationalDivision.rationalEq_recode (cell A zero zero))))
      (rationalEq_refl (cell A one one)))

/-- Determinant of a `2 × 2` upper-triangular matrix `((a00, a01), (0, a11))`. -/
theorem determinant_upper_2x2 (a00 a01 a11 : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (mat2x2 a00 a01 scalarZero a11) two)
      (multiply a00 a11) := by
  let U := mat2x2 a00 a01 scalarZero a11
  have hUp : Γ ⊢[PRAAx] upperTriangular U two := by
    unfold upperTriangular upperTriangularRow
    ipra_enter [hr, _hc, hcr] using [U, subst_upperTriangularRow, subst_rationalEq, subst_cell,
      subst_mat2x2, RationalGaussianEmbedding.subst_scalarZero, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    let s2 (t : PTm n) := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) t)
    refine cases_num 1 (Order.le_of_lt_succ hr) (fun ri hri => .impI ?_)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hri with rfl | rfl
    · exact .botE _ (lt_irrefl zero Fm.bot
        (lt_of_le_of_lt (zero_le _) (lt_of_lt_of_le hcr.wk (le_congr (.eqRefl _) Prf.hyp0 (le_refl _)))))
    · refine cases_num 0 (Order.le_of_lt_succ (lt_congr (.eqRefl _) Prf.hyp0 hcr.wk))
        (fun cj hcj => .impI ?_)
      have hcj0 : cj = 0 := by omega
      subst hcj0
      exact rationalEq_of_eq ((cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0).eqTrans
        (mat2x2_10 (s2 a00) (s2 a01) scalarZero (s2 a11)))
  exact rationalEq_trans (upper_triangular_determinant U two hUp)
    (rationalEq_trans (diagonalProduct_two U)
      (rationalEq_multiply_congr
        (rationalEq_of_eq (mat2x2_00 a00 a01 scalarZero a11))
        (rationalEq_of_eq (mat2x2_11 a00 a01 scalarZero a11))))

/-- Determinant of a `2 × 2` lower-triangular matrix `((a00, 0), (a10, a11))`. -/
theorem determinant_lower_2x2 (a00 a10 a11 : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (mat2x2 a00 scalarZero a10 a11) two)
      (multiply a00 a11) := by
  let L := mat2x2 a00 scalarZero a10 a11
  have hLow : Γ ⊢[PRAAx] lowerTriangular L two := by
    unfold lowerTriangular lowerTriangularRow
    ipra_enter [_hr, hc, hrc] using [L, subst_lowerTriangularRow, subst_rationalEq, subst_cell,
      subst_mat2x2, RationalGaussianEmbedding.subst_scalarZero, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    let s2 (t : PTm n) := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) t)
    refine cases_num 1 (Order.le_of_lt_succ hc) (fun cj hcj => .impI ?_)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcj with rfl | rfl
    · exact .botE _ (lt_irrefl zero Fm.bot
        (lt_of_le_of_lt (zero_le _) (lt_of_lt_of_le hrc.wk (le_congr (.eqRefl _) Prf.hyp0 (le_refl _)))))
    · refine cases_num 0 (Order.le_of_lt_succ (lt_congr (.eqRefl _) Prf.hyp0 hrc.wk))
        (fun ri hri => .impI ?_)
      have hri0 : ri = 0 := by omega
      subst hri0
      exact rationalEq_of_eq ((cell_congr (.eqRefl _) Prf.hyp0 Prf.hyp1).eqTrans
        (mat2x2_01 (s2 a00) scalarZero (s2 a10) (s2 a11)))
  exact rationalEq_trans (lower_triangular_determinant L two hLow)
    (rationalEq_trans (diagonalProduct_two L)
      (rationalEq_multiply_congr
        (rationalEq_of_eq (mat2x2_00 a00 scalarZero a10 a11))
        (rationalEq_of_eq (mat2x2_11 a00 scalarZero a10 a11))))

/-! ## Section 2: Fixed Matrix `B₀ = ((6, 1/7), (3, 2/7))`, `H₀ = I₂`, and Multi-Prime Valuations -/

/-- The fixed `2 × 2` rational matrix `B₀ = ((6, 1/7), (3, 2/7))` (`rh_order.tex` line 166). -/
def B0 : PTm n :=
  mat2x2 (nfrac (num 6) one) (nfrac one (num 7))
    (nfrac (num 3) one) (nfrac two (num 7))

/-- The fixed `2 × 2` identity Gram metric `H₀ = I₂`. -/
def H0 : PTm n :=
  identityMat two

/-- The fixed Gram determinant `Q₀ = det(B₀ᵀ H₀ B₀)`. -/
def Q0 : PTm n :=
  determinant (gramMatrix H0 B0 two) two

/-- Target column `Y₀ = subMat B₀ 0 0 2 1 = ((6), (3))` (`u = 1`). -/
def Y0 : PTm n :=
  subMat B0 zero zero two one

/-- Auxiliary column `Z₀ = subMat B₀ 0 1 2 1 = ((1/7), (2/7))` (`c = 1`). -/
def Z0 : PTm n :=
  subMat B0 zero one two one

@[simp] private theorem subst_B0 {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ B0 = B0 := by
  change Syn.subst σ (mat2x2 (nfrac (num 6) (num 1)) (nfrac (num 1) (num 7))
    (nfrac (num 3) (num 1)) (nfrac (num 2) (num 7))) = _
  simp only [subst_mat2x2, subst_nfrac_num]; rfl

@[simp] private theorem subst_Y0 {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ Y0 = Y0 := by
  simp only [Y0, RationalBlockMatrices.subst_subMat, subst_B0, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]

@[simp] private theorem subst_Z0 {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ Z0 = Z0 := by
  simp only [Z0, RationalBlockMatrices.subst_subMat, subst_B0, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]

private def L_B0 : PTm n :=
  mat2x2 scalarOne scalarZero (nfrac one two) scalarOne

private def U_B0 : PTm n :=
  mat2x2 (nfrac (num 6) one) (nfrac one (num 7)) scalarZero (nfrac (num 3) (num 14))

private theorem B0_00 : Γ ⊢[PRAAx] cell B0 zero zero ≐ nfrac (num 6) one :=
  mat2x2_00 (nfrac (num 6) one) (nfrac one (num 7)) (nfrac (num 3) one) (nfrac two (num 7))
private theorem B0_01 : Γ ⊢[PRAAx] cell B0 zero one ≐ nfrac one (num 7) :=
  mat2x2_01 (nfrac (num 6) one) (nfrac one (num 7)) (nfrac (num 3) one) (nfrac two (num 7))
private theorem B0_10 : Γ ⊢[PRAAx] cell B0 one zero ≐ nfrac (num 3) one :=
  mat2x2_10 (nfrac (num 6) one) (nfrac one (num 7)) (nfrac (num 3) one) (nfrac two (num 7))
private theorem B0_11 : Γ ⊢[PRAAx] cell B0 one one ≐ nfrac two (num 7) :=
  mat2x2_11 (nfrac (num 6) one) (nfrac one (num 7)) (nfrac (num 3) one) (nfrac two (num 7))

private theorem L_B0_00 : Γ ⊢[PRAAx] cell L_B0 zero zero ≐ scalarOne :=
  mat2x2_00 scalarOne scalarZero (nfrac one two) scalarOne
private theorem L_B0_01 : Γ ⊢[PRAAx] cell L_B0 zero one ≐ scalarZero :=
  mat2x2_01 scalarOne scalarZero (nfrac one two) scalarOne
private theorem L_B0_10 : Γ ⊢[PRAAx] cell L_B0 one zero ≐ nfrac one two :=
  mat2x2_10 scalarOne scalarZero (nfrac one two) scalarOne
private theorem L_B0_11 : Γ ⊢[PRAAx] cell L_B0 one one ≐ scalarOne :=
  mat2x2_11 scalarOne scalarZero (nfrac one two) scalarOne

private theorem U_B0_00 : Γ ⊢[PRAAx] cell U_B0 zero zero ≐ nfrac (num 6) one :=
  mat2x2_00 (nfrac (num 6) one) (nfrac one (num 7)) scalarZero (nfrac (num 3) (num 14))
private theorem U_B0_01 : Γ ⊢[PRAAx] cell U_B0 zero one ≐ nfrac one (num 7) :=
  mat2x2_01 (nfrac (num 6) one) (nfrac one (num 7)) scalarZero (nfrac (num 3) (num 14))
private theorem U_B0_10 : Γ ⊢[PRAAx] cell U_B0 one zero ≐ scalarZero :=
  mat2x2_10 (nfrac (num 6) one) (nfrac one (num 7)) scalarZero (nfrac (num 3) (num 14))
private theorem U_B0_11 : Γ ⊢[PRAAx] cell U_B0 one one ≐ nfrac (num 3) (num 14) :=
  mat2x2_11 (nfrac (num 6) one) (nfrac one (num 7)) scalarZero (nfrac (num 3) (num 14))

private theorem prime_2 : Γ ⊢[PRAAx] prime (num 2) :=
  prime_num 2 1 (by decide) (by decide) (by decide)

private theorem prime_3 : Γ ⊢[PRAAx] prime (num 3) :=
  prime_num 3 1 (by decide) (by decide) (by decide)

private theorem prime_5 : Γ ⊢[PRAAx] prime (num 5) :=
  prime_num 5 2 (by decide) (by decide) (by decide)

private theorem prime_7 : Γ ⊢[PRAAx] prime (num 7) :=
  prime_num 7 2 (by decide) (by decide) (by decide)

/-- Exact LU factorization `B₀ ≡ L_B0 · U_B0` and exact determinant `det(B₀) = 9/7` (`nonzero`). -/
theorem B0_determinant_eq :
    Γ ⊢[PRAAx] nonzero (determinant B0 two) ⋏
      rationalEq (determinant B0 two) (nfrac (num 9) (num 7)) := by
  have h0lt : Γ ⊢[PRAAx] lt zero two := num_lt (a := 0) (b := 2) (by decide)
  have h1lt : Γ ⊢[PRAAx] lt one two := num_lt (a := 1) (b := 2) (by decide)
  have hLU : Γ ⊢[PRAAx] matEq B0 (matMul L_B0 U_B0 two two two) two two := by
    refine matEq_2x2_of_cells B0 (matMul L_B0 U_B0 two two two) ?_ ?_ ?_ ?_
    · have m := matMul_cell_two L_B0 U_B0 two two zero zero h0lt h0lt
      have c := rationalEq_add_congr (Γ := Γ)
        (rationalEq_multiply_congr (rationalEq_of_eq L_B0_00) (rationalEq_of_eq U_B0_00))
        (rationalEq_multiply_congr (rationalEq_of_eq L_B0_01) (rationalEq_of_eq U_B0_10))
      have r := qfrac_dot2_eq (Γ := Γ) 1 6 0 0 6 1 1 1 1 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact rationalEq_trans (rationalEq_of_eq B0_00)
        (rationalEq_symm (rationalEq_trans m (rationalEq_trans c r)))
    · have m := matMul_cell_two L_B0 U_B0 two two zero one h0lt h1lt
      have c := rationalEq_add_congr (Γ := Γ)
        (rationalEq_multiply_congr (rationalEq_of_eq L_B0_00) (rationalEq_of_eq U_B0_01))
        (rationalEq_multiply_congr (rationalEq_of_eq L_B0_01) (rationalEq_of_eq U_B0_11))
      have r := qfrac_dot2_eq (Γ := Γ) 1 1 0 3 1 1 7 1 14 7
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact rationalEq_trans (rationalEq_of_eq B0_01)
        (rationalEq_symm (rationalEq_trans m (rationalEq_trans c r)))
    · have m := matMul_cell_two L_B0 U_B0 two two one zero h1lt h0lt
      have c := rationalEq_add_congr (Γ := Γ)
        (rationalEq_multiply_congr (rationalEq_of_eq L_B0_10) (rationalEq_of_eq U_B0_00))
        (rationalEq_multiply_congr (rationalEq_of_eq L_B0_11) (rationalEq_of_eq U_B0_10))
      have r := qfrac_dot2_eq (Γ := Γ) 1 6 1 0 3 2 1 1 1 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact rationalEq_trans (rationalEq_of_eq B0_10)
        (rationalEq_symm (rationalEq_trans m (rationalEq_trans c r)))
    · have m := matMul_cell_two L_B0 U_B0 two two one one h1lt h1lt
      have c := rationalEq_add_congr (Γ := Γ)
        (rationalEq_multiply_congr (rationalEq_of_eq L_B0_10) (rationalEq_of_eq U_B0_01))
        (rationalEq_multiply_congr (rationalEq_of_eq L_B0_11) (rationalEq_of_eq U_B0_11))
      have r := qfrac_dot2_eq (Γ := Γ) 1 1 1 3 2 2 7 1 14 7
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact rationalEq_trans (rationalEq_of_eq B0_11)
        (rationalEq_symm (rationalEq_trans m (rationalEq_trans c r)))
  have hDetL : Γ ⊢[PRAAx] rationalEq (determinant L_B0 two) scalarOne :=
    rationalEq_trans (determinant_lower_2x2 scalarOne (nfrac one two) scalarOne)
      (qfrac_mul_eq 1 1 1 1 1 1 (by decide) (by decide) (by decide) (by decide))
  have hDetU : Γ ⊢[PRAAx] rationalEq (determinant U_B0 two) (nfrac (num 9) (num 7)) :=
    rationalEq_trans
      (determinant_upper_2x2 (nfrac (num 6) one) (nfrac one (num 7)) (nfrac (num 3) (num 14)))
      (qfrac_mul_eq 6 3 9 1 14 7 (by decide) (by decide) (by decide) (by decide))
  have hDetB : Γ ⊢[PRAAx] rationalEq (determinant B0 two) (nfrac (num 9) (num 7)) :=
    rationalEq_trans (determinant_congr_matEq B0 (matMul L_B0 U_B0 two two two) two hLU)
      (rationalEq_trans (determinant_matMul L_B0 U_B0 two)
        (rationalEq_trans (rationalEq_multiply_congr hDetL hDetU)
          (qfrac_mul_eq 1 9 9 1 7 7 (by decide) (by decide) (by decide) (by decide))))
  have h97nz := (value_nfrac (Γ := Γ) 3 9 7 2 0 1 7 prime_3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).andE₁
  exact .andI (nonzero_of_rationalEq h97nz hDetB) hDetB

private theorem value_H0_zero (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (determinant H0 two) ⋏
      ZT.eq (value p (determinant H0 two)) (ZT.ofNat zero) := by
  have h1 := value_of_representation p scalarOne one (ZT.ofNat one) hp
    (le_congr (.eqRefl one) (zabs_ofNat one).eqSymm (le_refl one))
    (le_refl one) (normalize_preserves_value (ZT.ofNat one) one (le_refl one))
  have num0 : Γ ⊢[PRAAx] val p (zabs (ZT.ofNat one)) ≐ zero :=
    (val_congr p (zabs_ofNat one)).eqTrans (val_one hp.andE₁)
  have den0 : Γ ⊢[PRAAx] val p one ≐ zero := val_one hp.andE₁
  have hOne0 : Γ ⊢[PRAAx] ZT.eq (value p scalarOne) (ZT.ofNat zero) :=
    ZT.derive ((ZT.toZ_eq h1.andE₂).trans (ZT.toZ_eq (ZT.eq_of_parts num0 den0)))
  have hc := congr_value p (determinant H0 two) scalarOne hp h1.andE₁ (determinant_identityMat two)
  exact .andI hc.andE₁ (ZT.derive ((ZT.toZ_eq hc.andE₂).trans (ZT.toZ_eq hOne0)))

/-- Exact Gram determinant `Q₀ = det(B₀ᵀ H₀ B₀) = 81/49` (`(9*9) / (7*7)`), `nonzero Q₀`. -/
theorem Q0_determinant_eq :
    Γ ⊢[PRAAx] nonzero Q0 ⋏
      rationalEq Q0 (nfrac (num 9 * num 9) (num 7 * num 7)) := by
  have hB0 := B0_determinant_eq (Γ := Γ)
  have hH0nz := (value_H0_zero (Γ := Γ) (num 2) prime_2).andE₁
  have hQnz : Γ ⊢[PRAAx] nonzero Q0 :=
    (gram_matrix_value (num 2) H0 B0 two prime_2 hH0nz hB0.andE₁).andE₁
  have hGramEq : Γ ⊢[PRAAx] matEq (gramMatrix H0 B0 two)
      (matMul (transpose B0 two two) B0 two two two) two two := by
    have p1 : Γ ⊢[PRAAx] matEq (gramMatrix H0 B0 two)
        (matMul (matMul (transpose B0 two two) H0 two two two) B0 two two two) two two :=
      matEq_trans
        (matEq_symm (RationalMatrixAlgebra.matEq_matMul_product _ B0 two))
        (matMul_congr_left B0 two two two
          (matEq_symm (RationalMatrixAlgebra.matEq_matMul_product (transpose B0 two two) H0 two)))
    exact matEq_trans p1 (matMul_congr_left B0 two two two
      (matMul_id_right (transpose B0 two two) two two))
  have hBtDet : Γ ⊢[PRAAx] rationalEq (determinant (transpose B0 two two) two)
      (nfrac (num 9) (num 7)) :=
    rationalEq_trans (determinant_transpose B0 two) hB0.andE₂
  have h7pos : Γ ⊢[PRAAx] le one (num 7) := num_le (a := 1) (b := 7) (by decide)
  have hSq : Γ ⊢[PRAAx] rationalEq (multiply (nfrac (num 9) (num 7)) (nfrac (num 9) (num 7)))
      (nfrac (num 9 * num 9) (num 7 * num 7)) :=
    rationalEq_of_represents
      (represents_multiply _ _ _ _ _ _ (rep_qfrac_int 9 7 (by decide)) (rep_qfrac_int 9 7 (by decide)))
      (normalize_preserves_value (ZT.ofNat (num 9 * num 9)) (num 7 * num 7)
        (positive_product h7pos h7pos))
      (positive_product h7pos h7pos) (positive_product h7pos h7pos)
      (ZT.derive (by
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul,
          toZ_zOfInt, groth_num]
        push_cast; ring))
  have hQeq : Γ ⊢[PRAAx] rationalEq Q0 (nfrac (num 9 * num 9) (num 7 * num 7)) :=
    rationalEq_trans (determinant_congr_matEq _ _ two hGramEq)
      (rationalEq_trans (determinant_matMul (transpose B0 two two) B0 two)
        (rationalEq_trans (rationalEq_multiply_congr hBtDet hB0.andE₂) hSq))
  exact .andI hQnz hQeq

/-- Exact multi-prime valuations of `det B₀ = 9/7` and `Q₀ = 81/49` across
`p ∈ {2, 3, 5, 7}` (including the unsupported denominator prime `p = 7` where `v_7(Q₀) = -2`). -/
theorem B0_and_Q0_multi_prime_valuations :
    Γ ⊢[PRAAx]
      ZT.eq (value (num 2) (determinant B0 two)) (ZT.ofNat zero) ⋏
      ZT.eq (value (num 2) Q0) (ZT.ofNat zero) ⋏
      ZT.eq (value (num 3) (determinant B0 two)) (ZT.ofNat two) ⋏
      ZT.eq (value (num 3) Q0) (ZT.ofNat (num 4)) ⋏
      ZT.eq (value (num 5) (determinant B0 two)) (ZT.ofNat zero) ⋏
      ZT.eq (value (num 5) Q0) (ZT.ofNat zero) ⋏
      ZT.eq (value (num 7) (determinant B0 two)) (- ZT.ofNat one) ⋏
      ZT.eq (value (num 7) Q0) (- ZT.ofNat two) := by
  have hB := B0_determinant_eq (Γ := Γ)
  have v2_97 := value_nfrac (Γ := Γ) 2 9 7 0 0 9 7 prime_2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have v3_97 := value_nfrac (Γ := Γ) 3 9 7 2 0 1 7 prime_3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have v5_97 := value_nfrac (Γ := Γ) 5 9 7 0 0 9 7 prime_5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have v7_97 := value_nfrac (Γ := Γ) 7 9 7 0 1 9 1 prime_7 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b2 : Γ ⊢[PRAAx] ZT.eq (value (num 2) (determinant B0 two)) (ZT.ofNat zero) :=
    ZT.derive ((ZT.toZ_eq (congr_value (num 2) _ _ prime_2 v2_97.andE₁ hB.andE₂).andE₂).trans
      (ZT.toZ_eq v2_97.andE₂))
  have b3 : Γ ⊢[PRAAx] ZT.eq (value (num 3) (determinant B0 two)) (ZT.ofNat two) :=
    ZT.derive ((ZT.toZ_eq (congr_value (num 3) _ _ prime_3 v3_97.andE₁ hB.andE₂).andE₂).trans
      (ZT.toZ_eq v3_97.andE₂))
  have b5 : Γ ⊢[PRAAx] ZT.eq (value (num 5) (determinant B0 two)) (ZT.ofNat zero) :=
    ZT.derive ((ZT.toZ_eq (congr_value (num 5) _ _ prime_5 v5_97.andE₁ hB.andE₂).andE₂).trans
      (ZT.toZ_eq v5_97.andE₂))
  have b7 : Γ ⊢[PRAAx] ZT.eq (value (num 7) (determinant B0 two)) (- ZT.ofNat one) :=
    ZT.derive (((ZT.toZ_eq (congr_value (num 7) _ _ prime_7 v7_97.andE₁ hB.andE₂).andE₂).trans
      (ZT.toZ_eq v7_97.andE₂)).trans (by
        change ZT.toZ Γ (⟨num 0, num 1⟩ : ZT n) = ZT.toZ Γ (- ZT.ofNat (num 1))
        simp only [ZT.toZ_neg, ZT.toZ_ofNat]
        simp only [ZT.toZ, groth_num]; push_cast; ring))
  have qOf (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) {vb vq : ZT n}
      (hvb : Γ ⊢[PRAAx] ZT.eq (value p (determinant B0 two)) vb)
      (hvq : ZT.toZ Γ (ZT.ofNat zero + ZT.ofNat two * vb) = ZT.toZ Γ vq) :
      Γ ⊢[PRAAx] ZT.eq (value p Q0) vq := by
    have hH := value_H0_zero p hp
    have hG := (gram_matrix_value p H0 B0 two hp hH.andE₁ hB.andE₁).andE₂
    refine ZT.derive ?_
    have eG := ZT.toZ_eq hG
    rw [← hvq]
    dsimp only [Q0]
    simp only [ZT.toZ_add, ZT.toZ_mul] at eG ⊢
    rw [eG, ZT.toZ_eq hH.andE₂, ZT.toZ_eq hvb]
  have q2 := qOf (num 2) prime_2 b2 (by
    change ZT.toZ Γ (ZT.ofNat (num 0) + ZT.ofNat (num 2) * ZT.ofNat (num 0)) = ZT.toZ Γ (ZT.ofNat (num 0))
    simp only [ZT.toZ_add, ZT.toZ_mul, toZ_ofNat_num]; push_cast; ring)
  have q3 := qOf (num 3) prime_3 b3 (by
    change ZT.toZ Γ (ZT.ofNat (num 0) + ZT.ofNat (num 2) * ZT.ofNat (num 2)) = ZT.toZ Γ (ZT.ofNat (num 4))
    simp only [ZT.toZ_add, ZT.toZ_mul, toZ_ofNat_num]; push_cast; ring)
  have q5 := qOf (num 5) prime_5 b5 (by
    change ZT.toZ Γ (ZT.ofNat (num 0) + ZT.ofNat (num 2) * ZT.ofNat (num 0)) = ZT.toZ Γ (ZT.ofNat (num 0))
    simp only [ZT.toZ_add, ZT.toZ_mul, toZ_ofNat_num]; push_cast; ring)
  have q7 := qOf (num 7) prime_7 b7 (by
    change ZT.toZ Γ (ZT.ofNat (num 0) + ZT.ofNat (num 2) * (- ZT.ofNat (num 1))) = ZT.toZ Γ (- ZT.ofNat (num 2))
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, toZ_ofNat_num]; push_cast; ring)
  exact .andI b2 (.andI q2 (.andI b3 (.andI q3 (.andI b5 (.andI q5 (.andI b7 q7))))))

/-! ## Section 3: Local Row Menus at `p = 3` and `p = 7` (`sections/rh_order.tex` line 166) -/

/-- Initial diagonal row menu `T₀ = diag(1, 3)` (`2 × 2`) at `p = 3`. -/
def T0_three : PTm n :=
  mat2x2 scalarOne scalarZero scalarZero (nfrac (num 3) one)

/-- Added row `(0, 1)` (`1 × 2`) at `p = 3`. -/
def row01 : PTm n :=
  mat1x2 scalarZero scalarOne

/-- Enlarged `3 × 2` (`(2 + 1) × 2`) row menu `T₁ = vcatMat (diag(1, 3)) (0, 1)` at `p = 3`. -/
def T1_three : PTm n :=
  vcatMat T0_three row01 two one two

/-- Optimal `7`-filtered row basis `D₇ = ((2, -1), (0, 7))` for `T = I₂` on `Z₀ = ((1/7), (2/7))`. -/
def D7_seven : PTm n :=
  mat2x2 (nfrac two one) (qfrac (zOfInt (-1)) one)
    scalarZero (nfrac (num 7) one)

private def C1_selectBody : PTm 3 :=
  condVal (isEq (var 0) zero)
    (condVal (isEq (var 1) zero) scalarOne scalarZero)
    (condVal (isEq (var 1) two) scalarOne scalarZero)

private def C1_select : PTm n :=
  table C1_selectBody two (two + one) zero

@[simp] private theorem subst_T0_three {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ T0_three = T0_three := by
  change Syn.subst σ (mat2x2 (nfrac (num 1) (num 1)) (nfrac (num 0) (num 1))
    (nfrac (num 0) (num 1)) (nfrac (num 3) (num 1))) = _
  simp only [subst_mat2x2, subst_nfrac_num]; rfl

@[simp] private theorem subst_row01 {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ row01 = row01 := by
  change Syn.subst σ (mat1x2 (nfrac (num 0) (num 1)) (nfrac (num 1) (num 1))) = _
  simp only [subst_mat1x2, subst_nfrac_num]; rfl

@[simp] private theorem subst_T1_three {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ T1_three = T1_three := by
  simp only [T1_three, RationalBlockMatrices.subst_vcatMat, subst_T0_three, subst_row01,
    PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

@[simp] private theorem subst_C1_select {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ C1_select = C1_select := by
  simp only [C1_select, subst_table, PTm.subst_add, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private def E2_select : PTm n := subMat C1_select one zero one (two + one)

@[simp] private theorem subst_E2_select {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ E2_select = E2_select := by
  simp only [E2_select, RationalBlockMatrices.subst_subMat, subst_C1_select,
    PTm.subst_add, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

@[simp] private theorem subst_D7_seven {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ D7_seven = D7_seven := by
  change Syn.subst σ (mat2x2 (nfrac (num 2) (num 1)) (qfrac (zOfInt (-1)) (num 1))
    (nfrac (num 0) (num 1)) (nfrac (num 7) (num 1))) = _
  simp only [subst_mat2x2, subst_nfrac_num, subst_qfrac_int]; rfl

private theorem T0_00 : Γ ⊢[PRAAx] cell T0_three zero zero ≐ scalarOne :=
  mat2x2_00 scalarOne scalarZero scalarZero (nfrac (num 3) one)
private theorem T0_01 : Γ ⊢[PRAAx] cell T0_three zero one ≐ scalarZero :=
  mat2x2_01 scalarOne scalarZero scalarZero (nfrac (num 3) one)
private theorem T0_10 : Γ ⊢[PRAAx] cell T0_three one zero ≐ scalarZero :=
  mat2x2_10 scalarOne scalarZero scalarZero (nfrac (num 3) one)
private theorem T0_11 : Γ ⊢[PRAAx] cell T0_three one one ≐ nfrac (num 3) one :=
  mat2x2_11 scalarOne scalarZero scalarZero (nfrac (num 3) one)

private theorem D7_00 : Γ ⊢[PRAAx] cell D7_seven zero zero ≐ nfrac two one :=
  mat2x2_00 (nfrac two one) (qfrac (zOfInt (-1)) one) scalarZero (nfrac (num 7) one)
private theorem D7_01 : Γ ⊢[PRAAx] cell D7_seven zero one ≐ qfrac (zOfInt (-1)) one :=
  mat2x2_01 (nfrac two one) (qfrac (zOfInt (-1)) one) scalarZero (nfrac (num 7) one)
private theorem D7_10 : Γ ⊢[PRAAx] cell D7_seven one zero ≐ scalarZero :=
  mat2x2_10 (nfrac two one) (qfrac (zOfInt (-1)) one) scalarZero (nfrac (num 7) one)
private theorem D7_11 : Γ ⊢[PRAAx] cell D7_seven one one ≐ nfrac (num 7) one :=
  mat2x2_11 (nfrac two one) (qfrac (zOfInt (-1)) one) scalarZero (nfrac (num 7) one)

private theorem Y0_cells :
    Γ ⊢[PRAAx] cell Y0 zero zero ≐ nfrac (num 6) one ⋏
      cell Y0 one zero ≐ nfrac (num 3) one := by
  have h0lt2 : Γ ⊢[PRAAx] lt zero two := num_lt (a := 0) (b := 2) (by decide)
  have h1lt2 : Γ ⊢[PRAAx] lt one two := num_lt (a := 1) (b := 2) (by decide)
  have h0lt1 : Γ ⊢[PRAAx] lt zero one := num_lt (a := 0) (b := 1) (by decide)
  exact .andI
    ((subMat_at B0 zero zero two one zero zero h0lt2 h0lt1).eqTrans
      ((cell_congr (.eqRefl B0) (zero_add zero) (zero_add zero)).eqTrans B0_00))
    ((subMat_at B0 zero zero two one one zero h1lt2 h0lt1).eqTrans
      ((cell_congr (.eqRefl B0) (zero_add one) (zero_add zero)).eqTrans B0_10))

private theorem Z0_cells :
    Γ ⊢[PRAAx] cell Z0 zero zero ≐ nfrac one (num 7) ⋏
      cell Z0 one zero ≐ nfrac two (num 7) := by
  have h0lt2 : Γ ⊢[PRAAx] lt zero two := num_lt (a := 0) (b := 2) (by decide)
  have h1lt2 : Γ ⊢[PRAAx] lt one two := num_lt (a := 1) (b := 2) (by decide)
  have h0lt1 : Γ ⊢[PRAAx] lt zero one := num_lt (a := 0) (b := 1) (by decide)
  exact .andI
    ((subMat_at B0 zero one two one zero zero h0lt2 h0lt1).eqTrans
      ((cell_congr (.eqRefl B0) (zero_add zero) (add_zero one)).eqTrans B0_01))
    ((subMat_at B0 zero one two one one zero h1lt2 h0lt1).eqTrans
      ((cell_congr (.eqRefl B0) (zero_add one) (add_zero one)).eqTrans B0_11))

private theorem Z0_integral_at_3 : Γ ⊢[PRAAx] integralRect (num 3) Z0 two one := by
  refine integralRect_intro (num 3) Z0 two one ?_
  let Δ := lt (var 0) one :: lt (var 1) two :: Γ.map (Fm.shift ∘ Fm.shift)
  have hGoal : Δ ⊢[PRAAx] integral (num 3) (cell Z0 (var 1) (var 0)) := by
    refine cases_num 1 (Order.le_of_lt_succ Prf.hyp1) (fun ri hri => .impI ?_)
    refine cases_num 0 (Order.le_of_lt_succ Prf.hyp0).wk (fun cj hcj => .impI ?_)
    have hcj0 : cj = 0 := by omega
    subst hcj0
    have hc : (var 0 ≐ zero) :: (var 1 ≐ num ri) :: Δ ⊢[PRAAx]
        cell Z0 (var 1) (var 0) ≐ cell Z0 (num ri) zero :=
      cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hri with rfl | rfl
    · exact integral_congr (.eqRefl _) (hc.eqTrans Z0_cells.andE₁).eqSymm
        (integral_qfrac_num 3 7 (ZT.ofNat one) prime_3 (by decide) (by decide))
    · exact integral_congr (.eqRefl _) (hc.eqTrans Z0_cells.andE₂).eqSymm
        (integral_qfrac_num 3 7 (ZT.ofNat two) prime_3 (by decide) (by decide))
  simpa only [Δ, Syn.shift, subst_Z0, subst_num, PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hGoal

private theorem Y0_integral_at_7 : Γ ⊢[PRAAx] integralRect (num 7) Y0 two one := by
  refine integralRect_intro (num 7) Y0 two one ?_
  let Δ := lt (var 0) one :: lt (var 1) two :: Γ.map (Fm.shift ∘ Fm.shift)
  have hGoal : Δ ⊢[PRAAx] integral (num 7) (cell Y0 (var 1) (var 0)) := by
    refine cases_num 1 (Order.le_of_lt_succ Prf.hyp1) (fun ri hri => .impI ?_)
    refine cases_num 0 (Order.le_of_lt_succ Prf.hyp0).wk (fun cj hcj => .impI ?_)
    have hcj0 : cj = 0 := by omega
    subst hcj0
    have hc : (var 0 ≐ zero) :: (var 1 ≐ num ri) :: Δ ⊢[PRAAx]
        cell Y0 (var 1) (var 0) ≐ cell Y0 (num ri) zero :=
      cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hri with rfl | rfl
    · exact integral_congr (.eqRefl _) (hc.eqTrans Y0_cells.andE₁).eqSymm
        (integral_qfrac_num 7 1 (ZT.ofNat (num 6)) prime_7 (by decide) (by decide))
    · exact integral_congr (.eqRefl _) (hc.eqTrans Y0_cells.andE₂).eqSymm
        (integral_qfrac_num 7 1 (ZT.ofNat (num 3)) prime_7 (by decide) (by decide))
  simpa only [Δ, Syn.shift, subst_Y0, subst_num, PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hGoal

private theorem T0_integral_at_3 : Γ ⊢[PRAAx] integralRect (num 3) T0_three two two :=
  integralRect_mat2x2 (num 3) scalarOne scalarZero scalarZero (nfrac (num 3) one)
    (RationalMatrixAlgebra.integral_one (num 3) prime_3)
    (RationalMatrixAlgebra.integral_zero (num 3) prime_3)
    (RationalMatrixAlgebra.integral_zero (num 3) prime_3)
    (integral_qfrac_num 3 1 (ZT.ofNat (num 3)) prime_3 (by decide) (by decide))

private theorem row01_integral_at_3 : Γ ⊢[PRAAx] integralRect (num 3) row01 one two :=
  integralRect_mat1x2 (num 3) scalarZero scalarOne
    (RationalMatrixAlgebra.integral_zero (num 3) prime_3)
    (RationalMatrixAlgebra.integral_one (num 3) prime_3)

private theorem T1_integral_at_3 : Γ ⊢[PRAAx] integralRect (num 3) T1_three (two + one) two :=
  integralRect_vcatMat (num 3) T0_three row01 two one two T0_integral_at_3 row01_integral_at_3

private theorem filteredCarryCost_zero_of_scaled_TY_integral
    (p T Y Z M : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (one + one) M)
    (hScaled : Γ ⊢[PRAAx] integralRect p
      (scaleMat (ratio p k.neg k.pos) (matMul T Y M (one + one) one) M one) M one) :
    Γ ⊢[PRAAx] filteredCarryCost p T Y Z M one one k ≐ zero := by
  let A := matMul T Y M (one + one) one
  let s := ratio p k.neg k.pos
  have hIdInt := integralRect_identityMat p one hp
  have hId1 : Γ ⊢[PRAAx] nonzero (determinant (identityMat one) one) ⋏
      ZT.eq (value p (determinant (identityMat one) one)) (ZT.ofNat zero) := by
    have h1 := value_of_representation p scalarOne one (ZT.ofNat one) hp
      (le_congr (.eqRefl one) (zabs_ofNat one).eqSymm (le_refl one))
      (le_refl one) (normalize_preserves_value (ZT.ofNat one) one (le_refl one))
    have num0 : Γ ⊢[PRAAx] val p (zabs (ZT.ofNat one)) ≐ zero :=
      (val_congr p (zabs_ofNat one)).eqTrans (val_one hp.andE₁)
    have den0 : Γ ⊢[PRAAx] val p one ≐ zero := val_one hp.andE₁
    have hOne0 : Γ ⊢[PRAAx] ZT.eq (value p scalarOne) (ZT.ofNat zero) :=
      ZT.derive ((ZT.toZ_eq h1.andE₂).trans (ZT.toZ_eq (ZT.eq_of_parts num0 den0)))
    have hc := congr_value p (determinant (identityMat one) one) scalarOne hp
      h1.andE₁ (determinant_identityMat one)
    exact .andI hc.andE₁ (ZT.derive ((ZT.toZ_eq hc.andE₂).trans (ZT.toZ_eq hOne0)))
  have hAId : Γ ⊢[PRAAx] integralRect p (scaleMat s (matMul A (identityMat one) M one one) M one) M one :=
    integralRect_congr_matEq p _ (scaleMat s A M one) M one hp
      (wellFormedRect_scaleMat s _ M one)
      (RationalLocalInversion.scaleMat_congr_matEq (rationalEq_refl s) (matMul_id_right A M one))
      hScaled
  have hOptLe0 : Γ ⊢[PRAAx] zle (ZT.ofNat (optCarryCost p A M one k)) (ZT.ofNat zero) :=
    zle_congr (ZT.derive rfl) hId1.andE₂
      (optCarryCost_optimal p A (identityMat one) M one k hp hIdInt hId1.andE₁ hAId)
  have hNatLe0 : Γ ⊢[PRAAx] le (optCarryCost p A M one k) zero :=
    le_congr (add_zero _) (add_zero _) hOptLe0
  exact le_antisymm
    (le_trans (filteredCarryCost_le_optCarryCost p T Y Z M one one k hp hNM) hNatLe0)
    (zero_le _)

private theorem gain_minus_carry_le_row_val
    (p T Y Z E M : PTm n) (k v0 : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (one + one) M)
    (hE : Γ ⊢[PRAAx] integralRect p E one M)
    (hETZ : Γ ⊢[PRAAx] integralRect p (matMul (matMul E T one M (one + one)) Z one (one + one) one) one one)
    (hEntryNz : Γ ⊢[PRAAx] nonzero (cell (matMul (matMul E T one M (one + one)) Y one (one + one) one) zero zero))
    (hEntryVal : Γ ⊢[PRAAx] ZT.eq
      (value p (cell (matMul (matMul E T one M (one + one)) Y one (one + one) one) zero zero)) v0) :
    Γ ⊢[PRAAx] zle (k - ZT.ofNat (filteredCarryCost p T Y Z M one one k)) v0 := by
  let N : PTm n := one + one
  let s := ratio p k.neg k.pos
  let D := filteredRowBasis p T Z M N one
  let U := filteredCarryMat p T Y Z M one one k
  have hFac := filteredRowBasis_universal_factor p T Z E one M N one hp hNM hE hETZ
  let Qmat := matMul
    (matMul (subMat (matMul E (RationalLocalInversion.ratSmithLinv p T M N) one M M) zero zero one N)
      (RationalLocalInversion.ratSmithLinv p (matMul (RationalLocalLattice.rowBasis p T M N) Z N N one) N one) one N N)
    (RationalLocalClearing.clearDiagInvMat p (matMul (RationalLocalLattice.rowBasis p T M N) Z N N one) N one N)
    one N N
  let S := scaleMat s (matMul (matMul D Y N N one) U N one one) N one
  have hQS_int : Γ ⊢[PRAAx] integralRect p (matMul Qmat S one N one) one one :=
    integralRect_matMul p Qmat S one N one hp hFac.andE₁
      (optCarryMat_clears p (matMul D Y N N one) N one k hp)
  have hQS_eq : Γ ⊢[PRAAx] matEq (matMul Qmat S one N one)
      (scaleMat s (matMul (matMul (matMul E T one M N) Y one N one) U one one one) one one) one one := by
    have p1 := scaleMat_mul_left (Γ := Γ) s Qmat (matMul (matMul D Y N N one) U N one one) one N one
    have p2 := RationalLocalInversion.scaleMat_congr_matEq (rationalEq_refl s)
      (matEq_trans
        (matEq_symm (matMul_assoc Qmat (matMul D Y N N one) U one N one one))
        (matMul_congr_left U one one one
          (matEq_trans (matEq_symm (matMul_assoc Qmat D Y one N N one))
            (matMul_congr_left Y one N one (matEq_symm hFac.andE₂)))))
    exact matEq_trans p1 p2
  have h0lt1 : Γ ⊢[PRAAx] lt zero one := num_lt (a := 0) (b := 1) (by decide)
  let ETY := matMul (matMul E T one M N) Y one N one
  have hCellEq : Γ ⊢[PRAAx] rationalEq (cell (matMul Qmat S one N one) zero zero)
      (multiply s (multiply (cell ETY zero zero) (cell U zero zero))) :=
    rationalEq_trans (matEq_at hQS_eq h0lt1 h0lt1)
      (rationalEq_trans (rationalEq_of_eq (scaleMat_at s (matMul ETY U one one one) one one zero zero h0lt1 h0lt1))
        (rationalEq_multiply_congr (rationalEq_refl s) (matMul_cell_one ETY U one one zero zero h0lt1 h0lt1)))
  have hsVal := value_ratio p k.neg k.pos hp
  have hUdet := optCarryMat_det_val p (matMul D Y N N one) N one k hp
  have hUcell := congr_value p (cell U zero zero) (determinant U one) hp hUdet.andE₁
    (rationalEq_symm (determinant_1x1 U))
  have hEU := value_multiply p (cell ETY zero zero) (cell U zero zero) hp hEntryNz hUcell.andE₁
  have hsEU := value_multiply p s (multiply (cell ETY zero zero) (cell U zero zero)) hp
    hsVal.andE₁ hEU.andE₁
  have hValQS := congr_value p (cell (matMul Qmat S one N one) zero zero) _ hp hsEU.andE₁ hCellEq
  have hDen0 := denominator_valuation_zero p (cell (matMul Qmat S one N one) zero zero) hp
    (integralRect_at hQS_int h0lt1 h0lt1)
  have hNonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (cell (matMul Qmat S one N one) zero zero)) := by
    let v := value p (cell (matMul Qmat S one N one) zero zero)
    change Γ ⊢[PRAAx] le (zero + v.neg) (v.pos + zero)
    exact le_congr ((zero_add _).eqTrans hDen0).eqSymm (.eqRefl _) (zero_le _)
  have es : ZT.toZ Γ (⟨k.neg, k.pos⟩ : ZT n) = ZT.toZ Γ (-k) := rfl
  have eTot : ZT.toZ Γ (value p (cell (matMul Qmat S one N one) zero zero)) =
      ZT.toZ Γ (-k + v0 + ZT.ofNat (filteredCarryCost p T Y Z M one one k)) := by
    have e1 := ZT.toZ_eq hValQS.andE₂
    have e2 := ZT.toZ_eq hsEU.andE₂
    have e3 := ZT.toZ_eq hsVal.andE₂
    have e4 := ZT.toZ_eq hEU.andE₂
    have e5 := ZT.toZ_eq hEntryVal
    have e6 := (ZT.toZ_eq hUcell.andE₂).trans (ZT.toZ_eq hUdet.andE₂)
    dsimp only [filteredCarryCost, D, N] at e6 ⊢
    simp only [ZT.toZ_add] at e2 e4 ⊢
    rw [e1, e2, e3, es, e4, e5, e6]; ring
  refine LeanProofs.IPRA.zle_of_comb (zsl hNonneg) ?_ (nn_zsl hNonneg)
  rw [zsl_def, eTot]
  simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero]
  ring

private theorem subst_lift2_pair (A B x : PTm n) :
    Syn.subst (Fin.cases A (Fin.cases B var))
      (Syn.subst (fun i : Fin n => (var i.succ.succ : PTm (n + 2))) x) = x := by
  rw [Syn.subst_subst]
  exact Syn.subst_id x

private theorem zsubst_lift2_pair (A B : PTm n) (k : ZT n) :
    ZT.subst (Fin.cases A (Fin.cases B var))
      (ZT.subst (fun i : Fin n => (var i.succ.succ : PTm (n + 2))) k) = k := by
  cases k with
  | mk kp kn =>
    simp only [ZT.subst, subst_lift2_pair]

private theorem filteredRowCost_congr_Z_N {p T Z1 Z2 M N1 N2 : PTm n}
    (hZ : Γ ⊢[PRAAx] Z1 ≐ Z2) (hN : Γ ⊢[PRAAx] N1 ≐ N2) :
    Γ ⊢[PRAAx] ZT.eq (filteredRowCost p T Z1 M N1 one) (filteredRowCost p T Z2 M N2 one) := by
  let σ1 : Fin (n + 2) → PTm n := Fin.cases Z1 (Fin.cases N1 var)
  let σ2 : Fin (n + 2) → PTm n := Fin.cases Z2 (Fin.cases N2 var)
  have hσ : ∀ i : Fin (n + 2), Γ ⊢[PRAAx] σ1 i ≐ σ2 i := by
    intro i
    refine Fin.cases hZ (fun j => Fin.cases hN (fun l => .eqRefl (var l)) j) i
  let l2 (x : PTm n) : PTm (n + 2) := Syn.subst (fun i => var i.succ.succ) x
  let base : ZT (n + 2) := filteredRowCost (l2 p) (l2 T) (var 0) (l2 M) (var (Fin.succ 0)) (num 1)
  have s1 : ZT.subst σ1 base = filteredRowCost p T Z1 M N1 one := by
    dsimp only [base, l2, σ1]
    simp only [RationalLocalLattice.subst_filteredRowCost, subst_lift2_pair,
      subst_num, Syn.subst_var, Fin.cases_zero, Fin.cases_succ]
    rfl
  have s2 : ZT.subst σ2 base = filteredRowCost p T Z2 M N2 one := by
    dsimp only [base, l2, σ2]
    simp only [RationalLocalLattice.subst_filteredRowCost, subst_lift2_pair,
      subst_num, Syn.subst_var, Fin.cases_zero, Fin.cases_succ]
    rfl
  have hpv : Γ ⊢[PRAAx] (filteredRowCost p T Z1 M N1 one).pos ≐
      (filteredRowCost p T Z2 M N2 one).pos := by
    rw [← congrArg ZT.pos s1, ← congrArg ZT.pos s2]; exact Prf.eqCongr _ hσ
  have hnv : Γ ⊢[PRAAx] (filteredRowCost p T Z1 M N1 one).neg ≐
      (filteredRowCost p T Z2 M N2 one).neg := by
    rw [← congrArg ZT.neg s1, ← congrArg ZT.neg s2]; exact Prf.eqCongr _ hσ
  exact ZT.derive (by simp only [ZT.toZ, natEq hpv, natEq hnv])

private theorem filteredStackGain_congr_YZ {p T Y1 Y2 Z1 Z2 M : PTm n} (k : ZT n)
    (hY : Γ ⊢[PRAAx] Y1 ≐ Y2) (hZ : Γ ⊢[PRAAx] Z1 ≐ Z2) :
    Γ ⊢[PRAAx] ZT.eq (filteredStackGain p T Y1 Z1 M one one k)
      (filteredStackGain p T Y2 Z2 M one one k) := by
  let σ1 : Fin (n + 2) → PTm n := Fin.cases Y1 (Fin.cases Z1 var)
  let σ2 : Fin (n + 2) → PTm n := Fin.cases Y2 (Fin.cases Z2 var)
  have hσ : ∀ i : Fin (n + 2), Γ ⊢[PRAAx] σ1 i ≐ σ2 i := by
    intro i
    refine Fin.cases hY (fun j => Fin.cases hZ (fun l => .eqRefl (var l)) j) i
  let l2 (x : PTm n) : PTm (n + 2) := Syn.subst (fun i => var i.succ.succ) x
  let base : ZT (n + 2) := filteredStackGain (l2 p) (l2 T) (var 0) (var (Fin.succ 0)) (l2 M)
    (num 1) (num 1) (ZT.subst (fun i => var i.succ.succ) k)
  have s1 : ZT.subst σ1 base = filteredStackGain p T Y1 Z1 M one one k := by
    dsimp only [base, l2, σ1]
    simp only [RationalLocalOptimalCarry.subst_filteredStackGain, subst_lift2_pair,
      zsubst_lift2_pair, subst_num, Syn.subst_var, Fin.cases_zero, Fin.cases_succ]
    rfl
  have s2 : ZT.subst σ2 base = filteredStackGain p T Y2 Z2 M one one k := by
    dsimp only [base, l2, σ2]
    simp only [RationalLocalOptimalCarry.subst_filteredStackGain, subst_lift2_pair,
      zsubst_lift2_pair, subst_num, Syn.subst_var, Fin.cases_zero, Fin.cases_succ]
    rfl
  have hpv : Γ ⊢[PRAAx] (filteredStackGain p T Y1 Z1 M one one k).pos ≐
      (filteredStackGain p T Y2 Z2 M one one k).pos := by
    rw [← congrArg ZT.pos s1, ← congrArg ZT.pos s2]; exact Prf.eqCongr _ hσ
  have hnv : Γ ⊢[PRAAx] (filteredStackGain p T Y1 Z1 M one one k).neg ≐
      (filteredStackGain p T Y2 Z2 M one one k).neg := by
    rw [← congrArg ZT.neg s1, ← congrArg ZT.neg s2]; exact Prf.eqCongr _ hσ
  exact ZT.derive (by simp only [ZT.toZ, natEq hpv, natEq hnv])

private theorem ratio_3_0_1_eq : Γ ⊢[PRAAx] ratio (num 3) zero one ≐ nfrac one (num 3) := by
  have h1 : Γ ⊢[PRAAx] pw (num 3) zero ≐ one := pw_zero (num 3)
  have h2 : Γ ⊢[PRAAx] pw (num 3) one ≐ num 3 := pw_one (num 3)
  unfold ratio nfrac
  ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with [h1, h2]
    using [subst_normalize, ZT.subst_ofNat]

private theorem T0_rowCost_at_3 :
    Γ ⊢[PRAAx] hasFullColRank (num 3) T0_three two two ⋏
      ZT.eq (filteredRowCost (num 3) T0_three Z0 two two one) (ZT.ofNat one) := by
  have hIdInt := integralRect_identityMat (Γ := Γ) (num 3) two prime_3
  have hIdT0 := matMul_id_left (Γ := Γ) T0_three two two
  have hT0Z_int : Γ ⊢[PRAAx] integralRect (num 3)
      (matMul (matMul (identityMat two) T0_three two two two) Z0 two two one) two one :=
    integralRect_matMul (num 3) _ Z0 two two one prime_3
      (integralRect_matMul (num 3) (identityMat two) T0_three two two two prime_3 hIdInt T0_integral_at_3)
      Z0_integral_at_3
  have hDetT0 : Γ ⊢[PRAAx] rationalEq (determinant T0_three two) (nfrac (num 3) one) :=
    rationalEq_trans (determinant_upper_2x2 scalarOne scalarZero (nfrac (num 3) one))
      (qfrac_mul_eq 1 3 3 1 1 1 (by decide) (by decide) (by decide) (by decide))
  have hv3_3 := value_nfrac (Γ := Γ) 3 3 1 1 0 1 1 prime_3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := congr_value (num 3) (determinant (matMul (identityMat two) T0_three two two two) two)
    (nfrac (num 3) one) prime_3 hv3_3.andE₁
    (rationalEq_trans (determinant_congr_matEq _ _ two hIdT0) hDetT0)
  let Qcoord : PTm n := filteredRowBasisCoord (num 3) T0_three Z0 two two one
  have hQcoordInt := filteredRowBasisCoord_integral (Γ := Γ) (num 3) T0_three Z0 two two one prime_3 (le_refl two)
  have hSpan : Γ ⊢[PRAAx] matEq (filteredRowBasis (num 3) T0_three Z0 two two one)
      (matMul Qcoord (matMul (identityMat two) T0_three two two two) two two two) two two :=
    matEq_trans (filteredRowBasis_eq_coord_T (num 3) T0_three Z0 two two one)
      (matMul_congr_right Qcoord two two two (matEq_symm hIdT0))
  have hRank := (RationalLocalLattice.filteredRowCost_le_of_filtered_rows (num 3) T0_three Z0
    (identityMat two) two two one prime_3 (le_refl two) hIdInt hT0Z_int hc.andE₁).andE₁
  have hEq := ZT.derive ((ZT.toZ_eq (filteredRowCost_eq_of_basis (num 3) T0_three Z0
    (identityMat two) Qcoord two two one prime_3 (le_refl two) hIdInt hT0Z_int
    hc.andE₁ hQcoordInt hSpan)).symm.trans ((ZT.toZ_eq hc.andE₂).trans (ZT.toZ_eq hv3_3.andE₂)))
  exact .andI hRank hEq

private theorem T0_scaled_TY_integral_at_3 :
    Γ ⊢[PRAAx] integralRect (num 3)
      (scaleMat (ratio (num 3) zero one) (matMul T0_three Y0 two two one) two one) two one := by
  refine integralRect_intro (num 3) _ two one ?_
  let Δ := lt (var 0) one :: lt (var 1) two :: Γ.map (Fm.shift ∘ Fm.shift)
  have h0lt2 : Δ ⊢[PRAAx] lt zero two := num_lt (a := 0) (b := 2) (by decide)
  have h1lt2 : Δ ⊢[PRAAx] lt one two := num_lt (a := 1) (b := 2) (by decide)
  have h0lt1 : Δ ⊢[PRAAx] lt zero one := num_lt (a := 0) (b := 1) (by decide)
  have hGoal : Δ ⊢[PRAAx] integral (num 3)
      (cell (scaleMat (ratio (num 3) zero one) (matMul T0_three Y0 two two one) two one)
        (var 1) (var 0)) := by
    refine cases_num 1 (Order.le_of_lt_succ Prf.hyp1) (fun ri hri => .impI ?_)
    refine cases_num 0 (Order.le_of_lt_succ Prf.hyp0).wk (fun cj hcj => .impI ?_)
    have hcj0 : cj = 0 := by omega
    subst hcj0
    have hc : (var 0 ≐ zero) :: (var 1 ≐ num ri) :: Δ ⊢[PRAAx]
        cell (scaleMat (ratio (num 3) zero one) (matMul T0_three Y0 two two one) two one) (var 1) (var 0) ≐
        cell (scaleMat (ratio (num 3) zero one) (matMul T0_three Y0 two two one) two one) (num ri) zero :=
      cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hri with rfl | rfl
    · let Γ0 := (var 0 ≐ zero) :: (var 1 ≐ zero) :: Δ
      have eSc := scaleMat_at (Γ := Γ0) (ratio (num 3) zero one) (matMul T0_three Y0 two two one)
        two one zero zero h0lt2.wk.wk h0lt1.wk.wk
      have eMul := matMul_cell_two (Γ := Γ0) T0_three Y0 two one zero zero h0lt2.wk.wk h0lt1.wk.wk
      have c := rationalEq_add_congr (Γ := Γ0)
        (rationalEq_multiply_congr (rationalEq_of_eq T0_00) (rationalEq_of_eq Y0_cells.andE₁))
        (rationalEq_multiply_congr (rationalEq_of_eq T0_01) (rationalEq_of_eq Y0_cells.andE₂))
      have d := qfrac_dot2_eq (Γ := Γ0) 1 6 0 3 6 1 1 1 1 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have m := qfrac_mul_eq (Γ := Γ0) 1 6 2 3 1 1
        (by decide) (by decide) (by decide) (by decide)
      have eVal := rationalEq_trans (rationalEq_of_eq eSc)
        (rationalEq_trans
          (rationalEq_multiply_congr (rationalEq_of_eq ratio_3_0_1_eq)
            (rationalEq_trans eMul (rationalEq_trans c d))) m)
      exact integral_congr (.eqRefl _) hc.eqSymm
        (RationalMatrixAlgebra.integral_of_rationalEq prime_3
          (RationalMatrixAlgebra.wellFormedRect_at (wellFormedRect_scaleMat _ _ two one) h0lt2.wk.wk h0lt1.wk.wk)
          eVal (integral_qfrac_num 3 1 (ZT.ofNat two) prime_3 (by decide) (by decide)))
    · let Γ1 := (var 0 ≐ zero) :: (var 1 ≐ one) :: Δ
      have eSc := scaleMat_at (Γ := Γ1) (ratio (num 3) zero one) (matMul T0_three Y0 two two one)
        two one one zero h1lt2.wk.wk h0lt1.wk.wk
      have eMul := matMul_cell_two (Γ := Γ1) T0_three Y0 two one one zero h1lt2.wk.wk h0lt1.wk.wk
      have c := rationalEq_add_congr (Γ := Γ1)
        (rationalEq_multiply_congr (rationalEq_of_eq T0_10) (rationalEq_of_eq Y0_cells.andE₁))
        (rationalEq_multiply_congr (rationalEq_of_eq T0_11) (rationalEq_of_eq Y0_cells.andE₂))
      have d := qfrac_dot2_eq (Γ := Γ1) 0 6 3 3 9 1 1 1 1 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have m := qfrac_mul_eq (Γ := Γ1) 1 9 3 3 1 1
        (by decide) (by decide) (by decide) (by decide)
      have eVal := rationalEq_trans (rationalEq_of_eq eSc)
        (rationalEq_trans
          (rationalEq_multiply_congr (rationalEq_of_eq ratio_3_0_1_eq)
            (rationalEq_trans eMul (rationalEq_trans c d))) m)
      exact integral_congr (.eqRefl _) hc.eqSymm
        (RationalMatrixAlgebra.integral_of_rationalEq prime_3
          (RationalMatrixAlgebra.wellFormedRect_at (wellFormedRect_scaleMat _ _ two one) h1lt2.wk.wk h0lt1.wk.wk)
          eVal (integral_qfrac_num 3 1 (ZT.ofNat (num 3)) prime_3 (by decide) (by decide)))
  simpa only [Δ, Syn.shift, RationalLocalInversion.subst_scaleMat, RationalPrimeValuation.subst_ratio,
    RationalMatrixAlgebra.subst_matMul, subst_T0_three, subst_Y0, subst_num,
    PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hGoal

/-- **Menu `T₀ = diag(1, 3)` at `p = 3` (`sections/rh_order.tex` line 166)**:
`T₀` has full column rank, `filteredRowCost = 1`, `filteredCarryCost (k = 1) = 0`,
`filteredStackGain (k = 1) = 0` (Gram floor `0 ≤ v_3(Q₀) = 4`), and `filteredStackGain k ≤ 0`
for every signed `k : ZT n`. -/
theorem three_initial_menu_filtered_bound (k : ZT n) :
    let N : PTm n := one + one
    let Y := subMat B0 zero zero N one
    let Z := subMat B0 zero one N one
    Γ ⊢[PRAAx]
      hasFullColRank (num 3) T0_three two two ⋏
      ZT.eq (filteredRowCost (num 3) T0_three Z0 two two one) (ZT.ofNat one) ⋏
      (filteredCarryCost (num 3) T0_three Y Z two one one (ZT.ofNat one) ≐ zero) ⋏
      ZT.eq (filteredStackGain (num 3) T0_three Y Z two one one (ZT.ofNat one)) (ZT.ofNat zero) ⋏
      zle (filteredStackGain (num 3) T0_three Y Z two one one k) (ZT.ofNat zero) ⋏
      zle (ZT.ofNat zero) (value (num 3) Q0) := by
  intro N Y Z
  have hYeq : Γ ⊢[PRAAx] Y ≐ Y0 := by
    dsimp only [Y, Y0, N]
    ipra_congr (subMat B0 zero zero (var 0) one : PTm 1) with [one_add_one]
      using [RationalBlockMatrices.subst_subMat, subst_B0, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have hZeq : Γ ⊢[PRAAx] Z ≐ Z0 := by
    dsimp only [Z, Z0, N]
    ipra_congr (subMat B0 zero one (var 0) one : PTm 1) with [one_add_one]
      using [RationalBlockMatrices.subst_subMat, subst_B0, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have hRC := T0_rowCost_at_3 (Γ := Γ)
  have hRowCostN : Γ ⊢[PRAAx] ZT.eq (filteredRowCost (num 3) T0_three Z two (one + one) one) (ZT.ofNat one) :=
    ZT.derive ((ZT.toZ_eq (filteredRowCost_congr_Z_N hZeq one_add_one)).trans (ZT.toZ_eq hRC.andE₂))
  have hNM : Γ ⊢[PRAAx] le N two := le_congr one_add_one.eqSymm (.eqRefl two) (le_refl two)
  have hCarry0 : Γ ⊢[PRAAx] filteredCarryCost (num 3) T0_three Y Z two one one (ZT.ofNat one) ≐ zero :=
    filteredCarryCost_zero_of_scaled_TY_integral (num 3) T0_three Y Z two (ZT.ofNat one) prime_3 hNM
      (integralRect_congr_matEq (num 3) _ _ two one prime_3 (wellFormedRect_scaleMat _ _ two one)
        (RationalLocalInversion.scaleMat_congr_matEq (rationalEq_refl _) (RationalMatrixAlgebra.matEq_of_eq
          (RationalMatrixAlgebra.matMul_congr (.eqRefl _) hYeq (.eqRefl _) one_add_one (.eqRefl _))))
        T0_scaled_TY_integral_at_3)
  have hGain1 : Γ ⊢[PRAAx] ZT.eq (filteredStackGain (num 3) T0_three Y Z two one one (ZT.ofNat one))
      (ZT.ofNat zero) := by
    apply ZT.derive; dsimp only [filteredStackGain]
    simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, natEq hCarry0, ZT.toZ_eq hRowCostN]
    simp only [one, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero, map_add, map_one, map_zero]
    ring
  -- Global upper bound `filteredStackGain k ≤ 0` via row `E0 = (1, 0)`
  let E0 : PTm n := mat1x2 scalarOne scalarZero
  have hE0Int : Γ ⊢[PRAAx] integralRect (num 3) E0 one two :=
    integralRect_mat1x2 (num 3) scalarOne scalarZero
      (RationalMatrixAlgebra.integral_one (num 3) prime_3)
      (RationalMatrixAlgebra.integral_zero (num 3) prime_3)
  have hET0Z : Γ ⊢[PRAAx] integralRect (num 3)
      (matMul (matMul E0 T0_three one two N) Z one N one) one one :=
    integralRect_matMul (num 3) _ Z one N one prime_3
      (integralRect_matMul (num 3) E0 T0_three one two N prime_3 hE0Int
        (RationalMatrixAlgebra.integralRect_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
          one_add_one.eqSymm T0_integral_at_3))
      (RationalMatrixAlgebra.integralRect_congr (.eqRefl _) hZeq.eqSymm one_add_one.eqSymm
        (.eqRefl _) Z0_integral_at_3)
  have h0lt1 : Γ ⊢[PRAAx] lt zero one := num_lt (a := 0) (b := 1) (by decide)
  have h0lt2 : Γ ⊢[PRAAx] lt zero two := num_lt (a := 0) (b := 2) (by decide)
  have h1lt2 : Γ ⊢[PRAAx] lt one two := num_lt (a := 1) (b := 2) (by decide)
  have e00 : Γ ⊢[PRAAx] cell E0 zero zero ≐ scalarOne :=
    (mat1x2_at scalarOne scalarZero zero zero h0lt1 h0lt2).eqTrans
      (condVal_one (isEq_of_eq (.eqRefl zero)))
  have e01 : Γ ⊢[PRAAx] cell E0 zero one ≐ scalarZero :=
    (mat1x2_at scalarOne scalarZero zero one h0lt1 h1lt2).eqTrans
      (condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide))))
  have hET0_eq : Γ ⊢[PRAAx] matEq (matMul E0 T0_three one two two) E0 one two := by
    refine matEq_1x2_of_cells _ _ ?_ ?_
    · exact rationalEq_trans (matMul_cell_two E0 T0_three one two zero zero h0lt1 h0lt2)
        (rationalEq_trans
          (rationalEq_add_congr
            (rationalEq_multiply_congr (rationalEq_of_eq e00) (rationalEq_of_eq T0_00))
            (rationalEq_multiply_congr (rationalEq_of_eq e01) (rationalEq_of_eq T0_10)))
          (rationalEq_trans (qfrac_dot2_eq 1 1 0 0 1 1 1 1 1 1
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (rationalEq_of_eq e00.eqSymm)))
    · exact rationalEq_trans (matMul_cell_two E0 T0_three one two zero one h0lt1 h1lt2)
        (rationalEq_trans
          (rationalEq_add_congr
            (rationalEq_multiply_congr (rationalEq_of_eq e00) (rationalEq_of_eq T0_01))
            (rationalEq_multiply_congr (rationalEq_of_eq e01) (rationalEq_of_eq T0_11)))
          (rationalEq_trans (qfrac_dot2_eq 1 0 0 3 0 1 1 1 1 1
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (rationalEq_of_eq e01.eqSymm)))
  have hDim : Γ ⊢[PRAAx] matMul (matMul E0 T0_three one two N) Y one N one ≐
      matMul (matMul E0 T0_three one two two) Y0 one two one :=
    RationalMatrixAlgebra.matMul_congr
      (RationalMatrixAlgebra.matMul_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) one_add_one)
      hYeq (.eqRefl _) one_add_one (.eqRefl _)
  have hETY_6 : Γ ⊢[PRAAx] rationalEq
      (cell (matMul (matMul E0 T0_three one two N) Y one N one) zero zero) (nfrac (num 6) one) :=
    rationalEq_trans (rationalEq_of_eq (cell_congr hDim (.eqRefl _) (.eqRefl _)))
      (rationalEq_trans (matEq_at (matMul_congr_left Y0 one two one hET0_eq) h0lt1 h0lt1)
        (rationalEq_trans (matMul_cell_two E0 Y0 one one zero zero h0lt1 h0lt1)
          (rationalEq_trans
            (rationalEq_add_congr
              (rationalEq_multiply_congr (rationalEq_of_eq e00) (rationalEq_of_eq Y0_cells.andE₁))
              (rationalEq_multiply_congr (rationalEq_of_eq e01) (rationalEq_of_eq Y0_cells.andE₂)))
            (qfrac_dot2_eq 1 6 0 3 6 1 1 1 1 1
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))
  have hv3_6 := value_nfrac (Γ := Γ) 3 6 1 1 0 2 1 prime_3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hETY_val := congr_value (num 3) _ (nfrac (num 6) one) prime_3 hv3_6.andE₁ hETY_6
  have hKeLe1 := gain_minus_carry_le_row_val (num 3) T0_three Y Z E0 two k (ZT.ofNat one)
    prime_3 hNM hE0Int hET0Z hETY_val.andE₁
    (ZT.derive ((ZT.toZ_eq hETY_val.andE₂).trans (ZT.toZ_eq hv3_6.andE₂)))
  have hGainLe0 : Γ ⊢[PRAAx] zle (filteredStackGain (num 3) T0_three Y Z two one one k) (ZT.ofNat zero) := by
    refine LeanProofs.IPRA.zle_of_comb (zsl hKeLe1) ?_ (nn_zsl hKeLe1)
    rw [zsl_def]; dsimp only [filteredStackGain]
    simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_eq hRowCostN]
    simp only [one, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero, map_add, map_one, map_zero]
    ring
  have hH0 := value_H0_zero (Γ := Γ) (num 3) prime_3
  have hB0 := B0_determinant_eq (Γ := Γ)
  have hGainCongr := filteredStackGain_congr_YZ (p := num 3) (T := T0_three) (M := two) (ZT.ofNat one)
    hYeq.eqSymm hZeq.eqSymm
  have hGramFloor0 : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value (num 3) Q0) := by
    have hRaw := gram_floor_of_filtered_gain (num 3) H0 B0 T0_three two two one one
      (ZT.ofNat one) (ZT.ofNat zero) (ZT.ofNat zero) prime_3 one_add_one (le_refl two)
      hRC.andE₁ hH0.andE₁ hB0.andE₁
      (zle_congr (ZT.derive rfl) (ZT.derive (ZT.toZ_eq hH0.andE₂).symm) (zle_refl _))
      (zle_congr (ZT.derive rfl)
        (ZT.derive ((ZT.toZ_eq hGain1).symm.trans (ZT.toZ_eq hGainCongr).symm))
        (zle_refl (ZT.ofNat zero)))
    exact zle_congr
      (ZT.derive (by
        change ZT.toZ Γ (ZT.ofNat (num 0) + ZT.ofNat (num 2) * ZT.ofNat (num 0)) = ZT.toZ Γ (ZT.ofNat (num 0))
        simp only [ZT.toZ_add, ZT.toZ_mul, toZ_ofNat_num]; push_cast; ring))
      (ZT.derive rfl) hRaw
  exact .andI hRC.andE₁ (.andI hRC.andE₂ (.andI hCarry0 (.andI hGain1 (.andI hGainLe0 hGramFloor0))))

private theorem C1_select_integral_and_mul_T1 :
    Γ ⊢[PRAAx] integralRect (num 3) C1_select two (two + one) ⋏
      matEq (matMul C1_select T1_three two (two + one) two) (identityMat two) two two := by
  let M : PTm n := two + one
  have hC1Int : Γ ⊢[PRAAx] integralRect (num 3) C1_select two M := by
    refine integralRect_intro (num 3) C1_select two M ?_
    let Δ := lt (var 0) (two + one) :: lt (var 1) two :: Γ.map (Fm.shift ∘ Fm.shift)
    have hM3 : Δ ⊢[PRAAx] lt (var 0) (num 3) := lt_congr (.eqRefl _) two_add_one Prf.hyp0
    have hGoal : Δ ⊢[PRAAx] integral (num 3) (cell C1_select (var 1) (var 0)) := by
      have hLook := table_lookup (Γ := Δ) C1_selectBody two (two + one) zero (var 1) (var 0) Prf.hyp1 Prf.hyp0
      refine cases_num 1 (Order.le_of_lt_succ Prf.hyp1) (fun ri hri => .impI ?_)
      refine cases_num 2 (Order.le_of_lt_succ hM3).wk (fun cj hcj => .impI ?_)
      have hri_cases : ri = 0 ∨ ri = 1 := by omega
      have hcj_cases : cj = 0 ∨ cj = 1 ∨ cj = 2 := by omega
      have eBody : (var 0 ≐ num cj) :: (var 1 ≐ num ri) :: Δ ⊢[PRAAx]
          cell C1_select (var 1) (var 0) ≐
            condVal (isEq (num ri) zero)
              (condVal (isEq (num cj) zero) scalarOne scalarZero)
              (condVal (isEq (num cj) two) scalarOne scalarZero) := by
        refine hLook.wk.wk.eqTrans ?_
        simp only [C1_selectBody, inst3, subst_condVal, subst_isEq,
          RationalGaussianEmbedding.subst_scalarOne, RationalGaussianEmbedding.subst_scalarZero,
          PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        exact condVal_congr (isEq_congr Prf.hyp1 (.eqRefl zero))
          (condVal_congr (isEq_congr Prf.hyp0 (.eqRefl zero)) (.eqRefl _) (.eqRefl _))
          (condVal_congr (isEq_congr Prf.hyp0 (.eqRefl two)) (.eqRefl _) (.eqRefl _))
      rcases hri_cases with rfl | rfl <;> rcases hcj_cases with rfl | rfl | rfl
      · exact integral_congr (.eqRefl _)
          (eBody.eqTrans ((condVal_one (isEq_of_eq (.eqRefl zero))).eqTrans
            (condVal_one (isEq_of_eq (.eqRefl zero))))).eqSymm
          (RationalMatrixAlgebra.integral_one (num 3) prime_3)
      · exact integral_congr (.eqRefl _)
          (eBody.eqTrans ((condVal_one (isEq_of_eq (.eqRefl zero))).eqTrans
            (condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide)))))).eqSymm
          (RationalMatrixAlgebra.integral_zero (num 3) prime_3)
      · exact integral_congr (.eqRefl _)
          (eBody.eqTrans ((condVal_one (isEq_of_eq (.eqRefl zero))).eqTrans
            (condVal_zero (isEq_of_ne (num_ne (a := 2) (b := 0) (by decide)))))).eqSymm
          (RationalMatrixAlgebra.integral_zero (num 3) prime_3)
      · exact integral_congr (.eqRefl _)
          (eBody.eqTrans ((condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide)))).eqTrans
            (condVal_zero (isEq_of_ne (num_ne (a := 0) (b := 2) (by decide)))))).eqSymm
          (RationalMatrixAlgebra.integral_zero (num 3) prime_3)
      · exact integral_congr (.eqRefl _)
          (eBody.eqTrans ((condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide)))).eqTrans
            (condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 2) (by decide)))))).eqSymm
          (RationalMatrixAlgebra.integral_zero (num 3) prime_3)
      · exact integral_congr (.eqRefl _)
          (eBody.eqTrans ((condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide)))).eqTrans
            (condVal_one (isEq_of_eq (.eqRefl two))))).eqSymm
          (RationalMatrixAlgebra.integral_one (num 3) prime_3)
    simpa only [Δ, M, Syn.shift, subst_C1_select, subst_num, PTm.subst_add, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hGoal
  have hC1T1 : Γ ⊢[PRAAx] matEq (matMul C1_select T1_three two M two) (identityMat two) two two := by
    have h0lt2 : Γ ⊢[PRAAx] lt zero two := num_lt (a := 0) (b := 2) (by decide)
    have h1lt2 : Γ ⊢[PRAAx] lt one two := num_lt (a := 1) (b := 2) (by decide)
    have h0lt1 : Γ ⊢[PRAAx] lt zero one := num_lt (a := 0) (b := 1) (by decide)
    have h0ltM : Γ ⊢[PRAAx] lt zero M := lt_congr (.eqRefl _) two_add_one.eqSymm (num_lt (a := 0) (b := 3) (by decide))
    have h1ltM : Γ ⊢[PRAAx] lt one M := lt_congr (.eqRefl _) two_add_one.eqSymm (num_lt (a := 1) (b := 3) (by decide))
    have h2ltM : Γ ⊢[PRAAx] lt two M := lt_congr (.eqRefl _) two_add_one.eqSymm (num_lt (a := 2) (b := 3) (by decide))
    have c1_at (r c : ℕ) (hr : Γ ⊢[PRAAx] lt (num r) two) (hc : Γ ⊢[PRAAx] lt (num c) M) :
        Γ ⊢[PRAAx] cell C1_select (num r) (num c) ≐
          condVal (isEq (num r) zero)
            (condVal (isEq (num c) zero) scalarOne scalarZero)
            (condVal (isEq (num c) two) scalarOne scalarZero) := by
      refine (table_lookup C1_selectBody two M zero (num r) (num c) hr hc).eqTrans ?_
      simp only [C1_selectBody, inst3, subst_condVal, subst_isEq,
        RationalGaussianEmbedding.subst_scalarOne, RationalGaussianEmbedding.subst_scalarZero,
        PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      exact .eqRefl _
    have c00 := (c1_at 0 0 h0lt2 h0ltM).eqTrans ((condVal_one (isEq_of_eq (.eqRefl zero))).eqTrans
      (condVal_one (isEq_of_eq (.eqRefl zero))))
    have c01 := (c1_at 0 1 h0lt2 h1ltM).eqTrans ((condVal_one (isEq_of_eq (.eqRefl zero))).eqTrans
      (condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide)))))
    have c02 := (c1_at 0 2 h0lt2 h2ltM).eqTrans ((condVal_one (isEq_of_eq (.eqRefl zero))).eqTrans
      (condVal_zero (isEq_of_ne (num_ne (a := 2) (b := 0) (by decide)))))
    have c10 := (c1_at 1 0 h1lt2 h0ltM).eqTrans ((condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide)))).eqTrans
      (condVal_zero (isEq_of_ne (num_ne (a := 0) (b := 2) (by decide)))))
    have c11 := (c1_at 1 1 h1lt2 h1ltM).eqTrans ((condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide)))).eqTrans
      (condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 2) (by decide)))))
    have c12 := (c1_at 1 2 h1lt2 h2ltM).eqTrans ((condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide)))).eqTrans
      (condVal_one (isEq_of_eq (.eqRefl two))))
    have t00 := (vcatMat_top T0_three row01 two one two zero zero h0lt2 h0lt2).eqTrans T0_00
    have t01 := (vcatMat_top T0_three row01 two one two zero one h0lt2 h1lt2).eqTrans T0_01
    have h2m2 : Γ ⊢[PRAAx] monus two two ≐ zero := Common.monus_of_eq (add_zero two).eqSymm
    have t20 := (vcatMat_bot T0_three row01 two one two two zero (le_refl two) h2ltM h0lt2).eqTrans
      ((cell_congr (.eqRefl row01) h2m2 (.eqRefl zero)).eqTrans
        ((mat1x2_at scalarZero scalarOne zero zero h0lt1 h0lt2).eqTrans
          (condVal_one (isEq_of_eq (.eqRefl zero)))))
    have t21 := (vcatMat_bot T0_three row01 two one two two one (le_refl two) h2ltM h1lt2).eqTrans
      ((cell_congr (.eqRefl row01) h2m2 (.eqRefl one)).eqTrans
        ((mat1x2_at scalarZero scalarOne zero one h0lt1 h1lt2).eqTrans
          (condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide))))))
    have dot3 (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
        Γ ⊢[PRAAx] rationalEq (cell (matMul C1_select T1_three two M two) i j)
          (add (add (multiply (cell C1_select i zero) (cell T1_three zero j))
                    (multiply (cell C1_select i one) (cell T1_three one j)))
               (multiply (cell C1_select i two) (cell T1_three two j))) := by
      have hDim : Γ ⊢[PRAAx] matMul C1_select T1_three two M two ≐
          matMul C1_select T1_three two (num 3) two :=
        RationalMatrixAlgebra.matMul_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) two_add_one (.eqRefl _)
      let X : PTm n := matrix C1_select two (num 3)
      let Ym : PTm n := matrix T1_three (num 3) two
      let p0 := multiply (cell C1_select i zero) (cell T1_three zero j)
      let p1 := multiply (cell C1_select i one) (cell T1_three one j)
      let p2 := multiply (cell C1_select i two) (cell T1_three two j)
      have h03 : Γ ⊢[PRAAx] lt zero (num 3) := num_lt (a := 0) (b := 3) (by decide)
      have h13 : Γ ⊢[PRAAx] lt one (num 3) := num_lt (a := 1) (b := 3) (by decide)
      have h23 : Γ ⊢[PRAAx] lt two (num 3) := num_lt (a := 2) (b := 3) (by decide)
      have hEmb := (embed_congr (cell_congr hDim (.eqRefl i) (.eqRefl j))).eqTrans
        (matMul_cell_embedding C1_select T1_three two (num 3) two i j hi hj)
      have tm0 : Γ ⊢[PRAAx] qmul (cell X i zero) (cell Ym zero j) ≐ embed p0 :=
        (qmul_congr (matrix_lookup _ _ _ i zero hi h03) (matrix_lookup _ _ _ zero j h03 hj)).eqTrans
          (embed_multiply _ _).eqSymm
      have tm1 : Γ ⊢[PRAAx] qmul (cell X i one) (cell Ym one j) ≐ embed p1 :=
        (qmul_congr (matrix_lookup _ _ _ i one hi h13) (matrix_lookup _ _ _ one j h13 hj)).eqTrans
          (embed_multiply _ _).eqSymm
      have tm2 : Γ ⊢[PRAAx] qmul (cell X i two) (cell Ym two j) ≐ embed p2 :=
        (qmul_congr (matrix_lookup _ _ _ i two hi h23) (matrix_lookup _ _ _ two j h23 hj)).eqTrans
          (embed_multiply _ _).eqSymm
      have s1 : Γ ⊢[PRAAx] scalarDot X Ym one i j ≐ embed p0 :=
        (scalar_dot_succ X Ym zero i j).eqTrans
          ((qadd_congr (scalar_dot_zero X Ym i j) tm0).eqTrans
            (qzero_add (embed p0) (embed_canonical p0)))
      have s2 : Γ ⊢[PRAAx] scalarDot X Ym two i j ≐ embed (add p0 p1) :=
        (scalar_dot_succ X Ym one i j).eqTrans
          ((qadd_congr s1 tm1).eqTrans (embed_add p0 p1).eqSymm)
      have s3 : Γ ⊢[PRAAx] scalarDot X Ym (num 3) i j ≐ embed (add (add p0 p1) p2) :=
        (scalar_dot_succ X Ym two i j).eqTrans
          ((qadd_congr s2 tm2).eqTrans (embed_add (add p0 p1) p2).eqSymm)
      exact (embed_eq_iff (cell (matMul C1_select T1_three two M two) i j) (add (add p0 p1) p2)).iffMp
        (hEmb.eqTrans s3)
    have zMul (x : PTm n) : Γ ⊢[PRAAx] rationalEq (multiply scalarZero x) scalarZero :=
      rationalEq_of_eq (RationalDivision.multiply_zero_left x)
    have addZ (x : PTm n) : Γ ⊢[PRAAx] rationalEq (add x scalarZero) x :=
      rationalEq_trans (rationalEq_of_eq (RationalDivision.add_zero_right x))
        (RationalDivision.rationalEq_recode x)
    have zAdd (x : PTm n) : Γ ⊢[PRAAx] rationalEq (add scalarZero x) x :=
      rationalEq_trans (rationalEq_of_eq (RationalDivision.add_zero_left x))
        (RationalDivision.rationalEq_recode x)
    refine matEq_2x2_of_cells _ _ ?_ ?_ ?_ ?_
    · exact rationalEq_trans (dot3 zero zero h0lt2 h0lt2)
        (rationalEq_trans
          (rationalEq_add_congr
            (rationalEq_trans
              (rationalEq_add_congr
                (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq c00) (rationalEq_of_eq t00))
                  (qfrac_mul_eq 1 1 1 1 1 1 (by decide) (by decide) (by decide) (by decide)))
                (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq c01) (rationalEq_refl _)) (zMul _)))
              (addZ _))
            (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq c02) (rationalEq_refl _)) (zMul _)))
          (rationalEq_trans (addZ _)
            (rationalEq_of_eq (identityMat_diag two zero zero h0lt2 h0lt2 (.eqRefl zero)).eqSymm)))
    · exact rationalEq_trans (dot3 zero one h0lt2 h1lt2)
        (rationalEq_trans
          (rationalEq_add_congr
            (rationalEq_trans
              (rationalEq_add_congr
                (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq c00) (rationalEq_of_eq t01))
                  (qfrac_mul_eq 1 0 0 1 1 1 (by decide) (by decide) (by decide) (by decide)))
                (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq c01) (rationalEq_refl _)) (zMul _)))
              (addZ _))
            (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq c02) (rationalEq_refl _)) (zMul _)))
          (rationalEq_trans (addZ _)
            (rationalEq_of_eq (identityMat_off two zero one h0lt2 h1lt2 (num_ne (a := 0) (b := 1) (by decide))).eqSymm)))
    · exact rationalEq_trans (dot3 one zero h1lt2 h0lt2)
        (rationalEq_trans
          (rationalEq_add_congr
            (rationalEq_trans
              (rationalEq_add_congr
                (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq c10) (rationalEq_refl _)) (zMul _))
                (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq c11) (rationalEq_refl _)) (zMul _)))
              (addZ _))
            (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq c12) (rationalEq_of_eq t20))
              (qfrac_mul_eq 1 0 0 1 1 1 (by decide) (by decide) (by decide) (by decide))))
          (rationalEq_trans (zAdd _)
            (rationalEq_of_eq (identityMat_off two one zero h1lt2 h0lt2 (num_ne (a := 1) (b := 0) (by decide))).eqSymm)))
    · exact rationalEq_trans (dot3 one one h1lt2 h1lt2)
        (rationalEq_trans
          (rationalEq_add_congr
            (rationalEq_trans
              (rationalEq_add_congr
                (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq c10) (rationalEq_refl _)) (zMul _))
                (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq c11) (rationalEq_refl _)) (zMul _)))
              (addZ _))
            (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq c12) (rationalEq_of_eq t21))
              (qfrac_mul_eq 1 1 1 1 1 1 (by decide) (by decide) (by decide) (by decide))))
          (rationalEq_trans (zAdd _)
            (rationalEq_of_eq (identityMat_diag two one one h1lt2 h1lt2 (.eqRefl one)).eqSymm)))
  exact .andI hC1Int hC1T1

private theorem T1_scaled_TY_integral_at_3 :
    Γ ⊢[PRAAx] integralRect (num 3)
      (scaleMat (ratio (num 3) zero one) (matMul T1_three Y0 (two + one) two one) (two + one) one)
      (two + one) one := by
  refine integralRect_intro (num 3) _ (two + one) one ?_
  let Δ := lt (var 0) one :: lt (var 1) (two + one) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hM3 : Δ ⊢[PRAAx] lt (var 1) (num 3) := lt_congr (.eqRefl _) two_add_one Prf.hyp1
  have h0lt2 : Δ ⊢[PRAAx] lt zero two := num_lt (a := 0) (b := 2) (by decide)
  have h1lt2 : Δ ⊢[PRAAx] lt one two := num_lt (a := 1) (b := 2) (by decide)
  have h0lt1 : Δ ⊢[PRAAx] lt zero one := num_lt (a := 0) (b := 1) (by decide)
  have h0ltM : Δ ⊢[PRAAx] lt zero (two + one) := lt_congr (.eqRefl _) two_add_one.eqSymm (num_lt (a := 0) (b := 3) (by decide))
  have h1ltM : Δ ⊢[PRAAx] lt one (two + one) := lt_congr (.eqRefl _) two_add_one.eqSymm (num_lt (a := 1) (b := 3) (by decide))
  have h2ltM : Δ ⊢[PRAAx] lt two (two + one) := lt_congr (.eqRefl _) two_add_one.eqSymm (num_lt (a := 2) (b := 3) (by decide))
  have h2m2 : Δ ⊢[PRAAx] monus two two ≐ zero := Common.monus_of_eq (add_zero two).eqSymm
  have hGoal : Δ ⊢[PRAAx] integral (num 3)
      (cell (scaleMat (ratio (num 3) zero one) (matMul T1_three Y0 (two + one) two one) (two + one) one)
        (var 1) (var 0)) := by
    refine cases_num 2 (Order.le_of_lt_succ hM3) (fun ri hri => .impI ?_)
    refine cases_num 0 (Order.le_of_lt_succ Prf.hyp0).wk (fun cj hcj => .impI ?_)
    have hcj0 : cj = 0 := by omega
    subst hcj0
    have hc : (var 0 ≐ zero) :: (var 1 ≐ num ri) :: Δ ⊢[PRAAx]
        cell (scaleMat (ratio (num 3) zero one) (matMul T1_three Y0 (two + one) two one) (two + one) one) (var 1) (var 0) ≐
        cell (scaleMat (ratio (num 3) zero one) (matMul T1_three Y0 (two + one) two one) (two + one) one) (num ri) zero :=
      cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0
    have hri_cases : ri = 0 ∨ ri = 1 ∨ ri = 2 := by omega
    rcases hri_cases with rfl | rfl | rfl
    · let Γ0 := (var 0 ≐ zero) :: (var 1 ≐ zero) :: Δ
      have eSc := scaleMat_at (Γ := Γ0) (ratio (num 3) zero one) (matMul T1_three Y0 (two + one) two one)
        (two + one) one zero zero h0ltM.wk.wk h0lt1.wk.wk
      have eMul := matMul_cell_two (Γ := Γ0) T1_three Y0 (two + one) one zero zero h0ltM.wk.wk h0lt1.wk.wk
      have t0 := (vcatMat_top (Γ := Γ0) T0_three row01 two one two zero zero h0lt2.wk.wk h0lt2.wk.wk).eqTrans T0_00
      have t1 := (vcatMat_top (Γ := Γ0) T0_three row01 two one two zero one h0lt2.wk.wk h1lt2.wk.wk).eqTrans T0_01
      have c := rationalEq_add_congr (Γ := Γ0)
        (rationalEq_multiply_congr (rationalEq_of_eq t0) (rationalEq_of_eq Y0_cells.andE₁))
        (rationalEq_multiply_congr (rationalEq_of_eq t1) (rationalEq_of_eq Y0_cells.andE₂))
      have d := qfrac_dot2_eq (Γ := Γ0) 1 6 0 3 6 1 1 1 1 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have m := qfrac_mul_eq (Γ := Γ0) 1 6 2 3 1 1
        (by decide) (by decide) (by decide) (by decide)
      have eVal := rationalEq_trans (rationalEq_of_eq eSc)
        (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq ratio_3_0_1_eq)
          (rationalEq_trans eMul (rationalEq_trans c d))) m)
      exact integral_congr (.eqRefl _) hc.eqSymm
        (RationalMatrixAlgebra.integral_of_rationalEq prime_3
          (RationalMatrixAlgebra.wellFormedRect_at (wellFormedRect_scaleMat _ _ (two + one) one) h0ltM.wk.wk h0lt1.wk.wk)
          eVal (integral_qfrac_num 3 1 (ZT.ofNat two) prime_3 (by decide) (by decide)))
    · let Γ1 := (var 0 ≐ zero) :: (var 1 ≐ one) :: Δ
      have eSc := scaleMat_at (Γ := Γ1) (ratio (num 3) zero one) (matMul T1_three Y0 (two + one) two one)
        (two + one) one one zero h1ltM.wk.wk h0lt1.wk.wk
      have eMul := matMul_cell_two (Γ := Γ1) T1_three Y0 (two + one) one one zero h1ltM.wk.wk h0lt1.wk.wk
      have t0 := (vcatMat_top (Γ := Γ1) T0_three row01 two one two one zero h1lt2.wk.wk h0lt2.wk.wk).eqTrans T0_10
      have t1 := (vcatMat_top (Γ := Γ1) T0_three row01 two one two one one h1lt2.wk.wk h1lt2.wk.wk).eqTrans T0_11
      have c := rationalEq_add_congr (Γ := Γ1)
        (rationalEq_multiply_congr (rationalEq_of_eq t0) (rationalEq_of_eq Y0_cells.andE₁))
        (rationalEq_multiply_congr (rationalEq_of_eq t1) (rationalEq_of_eq Y0_cells.andE₂))
      have d := qfrac_dot2_eq (Γ := Γ1) 0 6 3 3 9 1 1 1 1 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have m := qfrac_mul_eq (Γ := Γ1) 1 9 3 3 1 1
        (by decide) (by decide) (by decide) (by decide)
      have eVal := rationalEq_trans (rationalEq_of_eq eSc)
        (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq ratio_3_0_1_eq)
          (rationalEq_trans eMul (rationalEq_trans c d))) m)
      exact integral_congr (.eqRefl _) hc.eqSymm
        (RationalMatrixAlgebra.integral_of_rationalEq prime_3
          (RationalMatrixAlgebra.wellFormedRect_at (wellFormedRect_scaleMat _ _ (two + one) one) h1ltM.wk.wk h0lt1.wk.wk)
          eVal (integral_qfrac_num 3 1 (ZT.ofNat (num 3)) prime_3 (by decide) (by decide)))
    · let Γ2 := (var 0 ≐ zero) :: (var 1 ≐ two) :: Δ
      have eSc := scaleMat_at (Γ := Γ2) (ratio (num 3) zero one) (matMul T1_three Y0 (two + one) two one)
        (two + one) one two zero h2ltM.wk.wk h0lt1.wk.wk
      have eMul := matMul_cell_two (Γ := Γ2) T1_three Y0 (two + one) one two zero h2ltM.wk.wk h0lt1.wk.wk
      have t0 := (vcatMat_bot (Γ := Γ2) T0_three row01 two one two two zero (le_refl two) h2ltM.wk.wk h0lt2.wk.wk).eqTrans
        ((cell_congr (.eqRefl row01) h2m2.wk.wk (.eqRefl zero)).eqTrans
          ((mat1x2_at scalarZero scalarOne zero zero h0lt1.wk.wk h0lt2.wk.wk).eqTrans
            (condVal_one (isEq_of_eq (.eqRefl zero)))))
      have t1 := (vcatMat_bot (Γ := Γ2) T0_three row01 two one two two one (le_refl two) h2ltM.wk.wk h1lt2.wk.wk).eqTrans
        ((cell_congr (.eqRefl row01) h2m2.wk.wk (.eqRefl one)).eqTrans
          ((mat1x2_at scalarZero scalarOne zero one h0lt1.wk.wk h1lt2.wk.wk).eqTrans
            (condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide))))))
      have c := rationalEq_add_congr (Γ := Γ2)
        (rationalEq_multiply_congr (rationalEq_of_eq t0) (rationalEq_of_eq Y0_cells.andE₁))
        (rationalEq_multiply_congr (rationalEq_of_eq t1) (rationalEq_of_eq Y0_cells.andE₂))
      have d := qfrac_dot2_eq (Γ := Γ2) 0 6 1 3 3 1 1 1 1 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have m := qfrac_mul_eq (Γ := Γ2) 1 3 1 3 1 1
        (by decide) (by decide) (by decide) (by decide)
      have eVal := rationalEq_trans (rationalEq_of_eq eSc)
        (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq ratio_3_0_1_eq)
          (rationalEq_trans eMul (rationalEq_trans c d))) m)
      exact integral_congr (.eqRefl _) hc.eqSymm
        (RationalMatrixAlgebra.integral_of_rationalEq prime_3
          (RationalMatrixAlgebra.wellFormedRect_at (wellFormedRect_scaleMat _ _ (two + one) one) h2ltM.wk.wk h0lt1.wk.wk)
          eVal (integral_qfrac_num 3 1 (ZT.ofNat one) prime_3 (by decide) (by decide)))
  simpa only [Δ, Syn.shift, RationalLocalInversion.subst_scaleMat, RationalPrimeValuation.subst_ratio,
    RationalMatrixAlgebra.subst_matMul, subst_T1_three, subst_Y0, subst_num,
    PTm.subst_add, PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hGoal

/-- **Enlarged Menu `T₁ = diag(1, 3) ∪ {(0, 1)}` at `p = 3` (`sections/rh_order.tex` line 166)**:
Keeping `B₀`, `H₀`, and `Q₀` fixed while adding row `(0, 1)` to `T₀ = diag(1, 3)` lowers
`filteredRowCost` from `1` to `0`, keeps `filteredCarryCost (k = 1) = 0`, strictly improves
`filteredStackGain (k = 1)` from `0` to `1` (global supremum `filteredStackGain k ≤ 1` for all
`k : ZT n`, below true order `v_3(det B₀) = 2`), and improves the certified Gram floor from `0 ≤ 4` to `2 ≤ 4`. -/
theorem three_enlarged_menu_filtered_bound (k : ZT n) :
    let N : PTm n := one + one
    let M : PTm n := two + one
    let Y := subMat B0 zero zero N one
    let Z := subMat B0 zero one N one
    Γ ⊢[PRAAx]
      hasFullColRank (num 3) T1_three M two ⋏
      ZT.eq (filteredRowCost (num 3) T1_three Z0 M two one) (ZT.ofNat zero) ⋏
      (filteredCarryCost (num 3) T1_three Y Z M one one (ZT.ofNat one) ≐ zero) ⋏
      ZT.eq (filteredStackGain (num 3) T1_three Y Z M one one (ZT.ofNat one)) (ZT.ofNat one) ⋏
      zle (filteredStackGain (num 3) T1_three Y Z M one one k) (ZT.ofNat one) ⋏
      zle (ZT.ofNat two) (value (num 3) Q0) := by
  intro N M Y Z
  have hYeq : Γ ⊢[PRAAx] Y ≐ Y0 := by
    dsimp only [Y, Y0, N]
    ipra_congr (subMat B0 zero zero (var 0) one : PTm 1) with [one_add_one]
      using [RationalBlockMatrices.subst_subMat, subst_B0, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have hZeq : Γ ⊢[PRAAx] Z ≐ Z0 := by
    dsimp only [Z, Z0, N]
    ipra_congr (subMat B0 zero one (var 0) one : PTm 1) with [one_add_one]
      using [RationalBlockMatrices.subst_subMat, subst_B0, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have h2leM : Γ ⊢[PRAAx] le two M := le_add_right two one
  have hNM : Γ ⊢[PRAAx] le N M := le_trans (le_congr one_add_one.eqSymm (.eqRefl two) (le_refl two)) h2leM
  have hC1 := C1_select_integral_and_mul_T1 (Γ := Γ)
  have hC1T1Z_int : Γ ⊢[PRAAx] integralRect (num 3)
      (matMul (matMul C1_select T1_three two M two) Z0 two two one) two one :=
    integralRect_matMul (num 3) _ Z0 two two one prime_3
      (integralRect_matMul (num 3) C1_select T1_three two M two prime_3 hC1.andE₁ T1_integral_at_3)
      Z0_integral_at_3
  have hH0_3 := value_H0_zero (Γ := Γ) (num 3) prime_3
  have hC1T1_det := congr_value (num 3) (determinant (matMul C1_select T1_three two M two) two)
    (determinant H0 two) prime_3 hH0_3.andE₁ (determinant_congr_matEq _ _ two hC1.andE₂)
  let F1 : PTm n := filteredRowBasis (num 3) T1_three Z0 M two one
  have hF1Int : Γ ⊢[PRAAx] integralRect (num 3) F1 two two :=
    integralRect_congr_matEq (num 3) F1
      (matMul (filteredRowBasisCoord (num 3) T1_three Z0 M two one) T1_three two M two)
      two two prime_3 (wellFormedRect_matMul _ _ _ _ _)
      (filteredRowBasis_eq_coord_T (num 3) T1_three Z0 M two one)
      (integralRect_matMul (num 3) _ T1_three two M two prime_3
        (filteredRowBasisCoord_integral (num 3) T1_three Z0 M two one prime_3 h2leM)
        T1_integral_at_3)
  have hSpan1 : Γ ⊢[PRAAx] matEq F1 (matMul F1 (matMul C1_select T1_three two M two) two two two) two two :=
    matEq_trans (matEq_symm (matMul_id_right F1 two two))
      (matMul_congr_right F1 two two two (matEq_symm hC1.andE₂))
  have hRank1 := (RationalLocalLattice.filteredRowCost_le_of_filtered_rows (num 3) T1_three Z0
    C1_select M two one prime_3 h2leM hC1.andE₁ hC1T1Z_int hC1T1_det.andE₁).andE₁
  have hRowCost1 : Γ ⊢[PRAAx] ZT.eq (filteredRowCost (num 3) T1_three Z0 M two one) (ZT.ofNat zero) :=
    ZT.derive ((ZT.toZ_eq (filteredRowCost_eq_of_basis (num 3) T1_three Z0 C1_select F1
      M two one prime_3 h2leM hC1.andE₁ hC1T1Z_int hC1T1_det.andE₁ hF1Int hSpan1)).symm.trans
      ((ZT.toZ_eq hC1T1_det.andE₂).trans (ZT.toZ_eq hH0_3.andE₂)))
  have hRowCost1N : Γ ⊢[PRAAx] ZT.eq (filteredRowCost (num 3) T1_three Z M (one + one) one) (ZT.ofNat zero) :=
    ZT.derive ((ZT.toZ_eq (filteredRowCost_congr_Z_N hZeq one_add_one)).trans (ZT.toZ_eq hRowCost1))
  have hCarry0 : Γ ⊢[PRAAx] filteredCarryCost (num 3) T1_three Y Z M one one (ZT.ofNat one) ≐ zero :=
    filteredCarryCost_zero_of_scaled_TY_integral (num 3) T1_three Y Z M (ZT.ofNat one) prime_3 hNM
      (integralRect_congr_matEq (num 3) _ _ M one prime_3 (wellFormedRect_scaleMat _ _ M one)
        (RationalLocalInversion.scaleMat_congr_matEq (rationalEq_refl _) (RationalMatrixAlgebra.matEq_of_eq
          (RationalMatrixAlgebra.matMul_congr (.eqRefl _) hYeq (.eqRefl _) one_add_one (.eqRefl _))))
        T1_scaled_TY_integral_at_3)
  have hGain1 : Γ ⊢[PRAAx] ZT.eq (filteredStackGain (num 3) T1_three Y Z M one one (ZT.ofNat one))
      (ZT.ofNat one) := by
    apply ZT.derive; dsimp only [filteredStackGain]
    simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, natEq hCarry0, ZT.toZ_eq hRowCost1N]
    simp only [one, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero, map_add, map_one, map_zero]
    ring
  -- Global upper bound `filteredStackGain k ≤ 1` via row `E2_select = subMat C1_select 1 0 1 M` (`(0, 0, 1)`)
  have hE2Int : Γ ⊢[PRAAx] integralRect (num 3) E2_select one M := by
    refine integralRect_intro (num 3) E2_select one M ?_
    let Δ := lt (var 0) (two + one) :: lt (var 1) one :: Γ.map (Fm.shift ∘ Fm.shift)
    have h1add : Δ ⊢[PRAAx] lt (one + var 1) two := by
      refine cases_num 0 (Order.le_of_lt_succ Prf.hyp1) (fun ri hri => .impI ?_)
      have hri0 : ri = 0 := by omega
      subst hri0
      exact lt_congr ((congrAdd (.eqRefl one) Prf.hyp0).eqTrans (add_zero one)).eqSymm
        (.eqRefl two) (num_lt (a := 1) (b := 2) (by decide))
    have hj0 : Δ ⊢[PRAAx] lt (zero + var 0) (two + one) :=
      lt_congr (zero_add (var 0)).eqSymm (.eqRefl _) Prf.hyp0
    have hC1_Δ : Δ ⊢[PRAAx] integralRect (num 3) C1_select two (two + one) := by
      simpa only [Δ, M, Fm.shift, List.map_map, Function.comp_apply,
        RationalMatrixAlgebra.subst_integralRect, subst_C1_select, subst_num, PTm.subst_add,
        PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.shift] using hC1.andE₁.shift.shift.wk.wk
    have hGoal : Δ ⊢[PRAAx] integral (num 3) (cell E2_select (var 1) (var 0)) :=
      integral_congr (.eqRefl _) (subMat_at C1_select one zero one (two + one) (var 1) (var 0)
        Prf.hyp1 Prf.hyp0).eqSymm (integralRect_at hC1_Δ h1add hj0)
    simpa only [Δ, M, Syn.shift, subst_E2_select, subst_num, PTm.subst_add, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hGoal
  have hE2T1Z : Γ ⊢[PRAAx] integralRect (num 3)
      (matMul (matMul E2_select T1_three one M N) Z one N one) one one :=
    integralRect_matMul (num 3) _ Z one N one prime_3
      (integralRect_matMul (num 3) E2_select T1_three one M N prime_3 hE2Int
        (RationalMatrixAlgebra.integralRect_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
          one_add_one.eqSymm T1_integral_at_3))
      (RationalMatrixAlgebra.integralRect_congr (.eqRefl _) hZeq.eqSymm one_add_one.eqSymm
        (.eqRefl _) Z0_integral_at_3)
  have h0lt1 : Γ ⊢[PRAAx] lt zero one := num_lt (a := 0) (b := 1) (by decide)
  have h0lt2 : Γ ⊢[PRAAx] lt zero two := num_lt (a := 0) (b := 2) (by decide)
  have h1lt2 : Γ ⊢[PRAAx] lt one two := num_lt (a := 1) (b := 2) (by decide)
  have hSubRow (j : ℕ) (hj : Γ ⊢[PRAAx] lt (num j) two) :
      Γ ⊢[PRAAx] rationalEq (cell (matMul E2_select T1_three one M two) zero (num j))
        (cell (matMul C1_select T1_three two M two) one (num j)) := by
    have hDim1 : Γ ⊢[PRAAx] matMul E2_select T1_three one M two ≐ matMul E2_select T1_three one (num 3) two :=
      RationalMatrixAlgebra.matMul_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) two_add_one (.eqRefl _)
    have hDim2 : Γ ⊢[PRAAx] matMul C1_select T1_three two M two ≐
        matMul C1_select T1_three two (num 3) two :=
      RationalMatrixAlgebra.matMul_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) two_add_one (.eqRefl _)
    have hEmb1 := (embed_congr (cell_congr hDim1 (.eqRefl _) (.eqRefl _))).eqTrans
      (matMul_cell_embedding E2_select T1_three one (num 3) two zero (num j) h0lt1 hj)
    have hEmb2 := (embed_congr (cell_congr hDim2 (.eqRefl _) (.eqRefl _))).eqTrans
      (matMul_cell_embedding C1_select T1_three two (num 3) two one (num j) h1lt2 hj)
    have hDot : Γ ⊢[PRAAx]
        scalarDot (matrix E2_select one (num 3)) (matrix T1_three (num 3) two) (num 3) zero (num j) ≐
        scalarDot (matrix C1_select two (num 3)) (matrix T1_three (num 3) two) (num 3) one (num j) := by
      unfold scalarDot
      refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody (num 3) _ _ ?_
      ipra_enter [hk]
      let k0 : PTm (n + 1) := var 0
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (num 3) :: List.map Fm.shift Γ
      have hk3 : Δ ⊢[PRAAx] lt k0 (num 3) := by simpa only [Δ, k0, shift_num] using hk
      have hkM : Δ ⊢[PRAAx] lt k0 (two + one) := lt_congr (.eqRefl _) two_add_one.eqSymm hk3
      have hSub := (subMat_at C1_select one zero one (two + one) zero k0
        (num_lt (a := 0) (b := 1) (by decide)) hkM).eqTrans
        (cell_congr (.eqRefl C1_select) (add_zero one) (zero_add k0))
      have hL := (matrix_lookup E2_select one (num 3) zero k0 (num_lt (a := 0) (b := 1) (by decide)) hk3).eqTrans
        ((embed_congr hSub).eqTrans
          (matrix_lookup C1_select two (num 3) one k0 (num_lt (a := 1) (b := 2) (by decide)) hk3).eqSymm)
      have e := (scalar_body_at (matrix E2_select one (num 3)) (matrix T1_three (num 3) two) zero (num j) k0).eqTrans
        ((qmul_congr hL (.eqRefl _)).eqTrans
          (scalar_body_at (matrix C1_select two (num 3)) (matrix T1_three (num 3) two) one (num j) k0).eqSymm)
      simpa only [k0, M, Syn.shift, GaussianRationalMatrixFiniteSums.subst_scalarData,
        RationalRowSpanGaussianEmbedding.subst_matrix, subst_E2_select,
        subst_C1_select, subst_T1_three, subst_num, PTm.subst_add, PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using e
    exact (embed_eq_iff _ _).iffMp (hEmb1.eqTrans (hDot.eqTrans hEmb2.eqSymm))
  have r00 : Γ ⊢[PRAAx] cell row01 zero zero ≐ scalarZero :=
    (mat1x2_at (Γ := Γ) scalarZero scalarOne zero zero h0lt1 h0lt2).eqTrans
      (condVal_one (isEq_of_eq (.eqRefl zero)))
  have r01 : Γ ⊢[PRAAx] cell row01 zero one ≐ scalarOne :=
    (mat1x2_at (Γ := Γ) scalarZero scalarOne zero one h0lt1 h1lt2).eqTrans
      (condVal_zero (isEq_of_ne (num_ne (a := 1) (b := 0) (by decide))))
  have hE2T1_eq : Γ ⊢[PRAAx] matEq (matMul E2_select T1_three one M two) row01 one two :=
    matEq_1x2_of_cells _ _
      (rationalEq_trans (hSubRow 0 h0lt2)
        (rationalEq_trans (matEq_at hC1.andE₂ h1lt2 h0lt2)
          (rationalEq_of_eq ((identityMat_off two one zero h1lt2 h0lt2
            (num_ne (a := 1) (b := 0) (by decide))).eqTrans r00.eqSymm))))
      (rationalEq_trans (hSubRow 1 h1lt2)
        (rationalEq_trans (matEq_at hC1.andE₂ h1lt2 h1lt2)
          (rationalEq_of_eq ((identityMat_diag two one one h1lt2 h1lt2 (.eqRefl one)).eqTrans r01.eqSymm))))
  have hDim : Γ ⊢[PRAAx] matMul (matMul E2_select T1_three one M N) Y one N one ≐
      matMul (matMul E2_select T1_three one M two) Y0 one two one :=
    RationalMatrixAlgebra.matMul_congr
      (RationalMatrixAlgebra.matMul_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) one_add_one)
      hYeq (.eqRefl _) one_add_one (.eqRefl _)
  have hE2TY_3 : Γ ⊢[PRAAx] rationalEq
      (cell (matMul (matMul E2_select T1_three one M N) Y one N one) zero zero) (nfrac (num 3) one) :=
    rationalEq_trans (rationalEq_of_eq (cell_congr hDim (.eqRefl _) (.eqRefl _)))
      (rationalEq_trans (matEq_at (matMul_congr_left Y0 one two one hE2T1_eq) h0lt1 h0lt1)
        (rationalEq_trans (matMul_cell_two row01 Y0 one one zero zero h0lt1 h0lt1)
          (rationalEq_trans
            (rationalEq_add_congr
              (rationalEq_multiply_congr (rationalEq_of_eq r00) (rationalEq_of_eq Y0_cells.andE₁))
              (rationalEq_multiply_congr (rationalEq_of_eq r01) (rationalEq_of_eq Y0_cells.andE₂)))
            (qfrac_dot2_eq 0 6 1 3 3 1 1 1 1 1
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))
  have hv3_3 := value_nfrac (Γ := Γ) 3 3 1 1 0 1 1 prime_3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hE2TY_val := congr_value (num 3) _ (nfrac (num 3) one) prime_3 hv3_3.andE₁ hE2TY_3
  have hKeLe1 := gain_minus_carry_le_row_val (num 3) T1_three Y Z E2_select M k (ZT.ofNat one)
    prime_3 hNM hE2Int hE2T1Z hE2TY_val.andE₁
    (ZT.derive ((ZT.toZ_eq hE2TY_val.andE₂).trans (ZT.toZ_eq hv3_3.andE₂)))
  have hGainLe1 : Γ ⊢[PRAAx] zle (filteredStackGain (num 3) T1_three Y Z M one one k) (ZT.ofNat one) := by
    refine LeanProofs.IPRA.zle_of_comb (zsl hKeLe1) ?_ (nn_zsl hKeLe1)
    rw [zsl_def]; dsimp only [filteredStackGain]
    simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_eq hRowCost1N]
    simp only [one, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero, map_add, map_one, map_zero]
    ring
  have hB0 := B0_determinant_eq (Γ := Γ)
  have hGainCongr := filteredStackGain_congr_YZ (p := num 3) (T := T1_three) (M := M) (ZT.ofNat one)
    hYeq.eqSymm hZeq.eqSymm
  have hGramFloor2 : Γ ⊢[PRAAx] zle (ZT.ofNat two) (value (num 3) Q0) := by
    have hRaw := gram_floor_of_filtered_gain (num 3) H0 B0 T1_three M two one one
      (ZT.ofNat one) (ZT.ofNat zero) (ZT.ofNat one) prime_3 one_add_one h2leM
      hRank1 hH0_3.andE₁ hB0.andE₁
      (zle_congr (ZT.derive rfl) (ZT.derive (ZT.toZ_eq hH0_3.andE₂).symm) (zle_refl _))
      (zle_congr (ZT.derive rfl)
        (ZT.derive ((ZT.toZ_eq hGain1).symm.trans (ZT.toZ_eq hGainCongr).symm))
        (zle_refl (ZT.ofNat one)))
    exact zle_congr
      (ZT.derive (by
        change ZT.toZ Γ (ZT.ofNat (num 0) + ZT.ofNat (num 2) * ZT.ofNat (num 1)) = ZT.toZ Γ (ZT.ofNat (num 2))
        simp only [ZT.toZ_add, ZT.toZ_mul, toZ_ofNat_num]; push_cast; ring))
      (ZT.derive rfl) hRaw
  exact .andI hRank1 (.andI hRowCost1 (.andI hCarry0 (.andI hGain1 (.andI hGainLe1 hGramFloor2))))

private theorem D7_clears_Z0_and_inverts :
    let e1Col := subMat (identityMat two) zero zero two one
    let D7_inv := scaleMat (nfrac one two) (hcatMat e1Col Z0 two one one) two two
    Γ ⊢[PRAAx] integralRect (num 7) D7_seven two two ⋏
      integralRect (num 7) (matMul (matMul D7_seven (identityMat two) two two two) Z0 two two one) two one ⋏
      matEq (matMul D7_inv D7_seven two two two) (identityMat two) two two := by
  intro e1Col D7_inv
  have hD7Int : Γ ⊢[PRAAx] integralRect (num 7) D7_seven two two :=
    integralRect_mat2x2 (num 7) (nfrac two one) (qfrac (zOfInt (-1)) one) scalarZero (nfrac (num 7) one)
      (integral_qfrac_num 7 1 (ZT.ofNat two) prime_7 (by decide) (by decide))
      (integral_qfrac_num 7 1 (zOfInt (-1)) prime_7 (by decide) (by decide))
      (RationalMatrixAlgebra.integral_zero (num 7) prime_7)
      (integral_qfrac_num 7 1 (ZT.ofNat (num 7)) prime_7 (by decide) (by decide))
  have hD7Z_int : Γ ⊢[PRAAx] integralRect (num 7)
      (matMul (matMul D7_seven (identityMat two) two two two) Z0 two two one) two one := by
    have hRhs : Γ ⊢[PRAAx] integralRect (num 7) (matMul D7_seven Z0 two two one) two one := by
      refine integralRect_intro (num 7) _ two one ?_
      let Δ := lt (var 0) one :: lt (var 1) two :: Γ.map (Fm.shift ∘ Fm.shift)
      have h0lt2 : Δ ⊢[PRAAx] lt zero two := num_lt (a := 0) (b := 2) (by decide)
      have h1lt2 : Δ ⊢[PRAAx] lt one two := num_lt (a := 1) (b := 2) (by decide)
      have h0lt1 : Δ ⊢[PRAAx] lt zero one := num_lt (a := 0) (b := 1) (by decide)
      have hGoal : Δ ⊢[PRAAx] integral (num 7) (cell (matMul D7_seven Z0 two two one) (var 1) (var 0)) := by
        refine cases_num 1 (Order.le_of_lt_succ Prf.hyp1) (fun ri hri => .impI ?_)
        refine cases_num 0 (Order.le_of_lt_succ Prf.hyp0).wk (fun cj hcj => .impI ?_)
        have hcj0 : cj = 0 := by omega
        subst hcj0
        have hc : (var 0 ≐ zero) :: (var 1 ≐ num ri) :: Δ ⊢[PRAAx]
            cell (matMul D7_seven Z0 two two one) (var 1) (var 0) ≐
            cell (matMul D7_seven Z0 two two one) (num ri) zero :=
          cell_congr (.eqRefl _) Prf.hyp1 Prf.hyp0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hri with rfl | rfl
        · let Γ0 := (var 0 ≐ zero) :: (var 1 ≐ zero) :: Δ
          have m := matMul_cell_two (Γ := Γ0) D7_seven Z0 two one zero zero h0lt2.wk.wk h0lt1.wk.wk
          have c := rationalEq_add_congr (Γ := Γ0)
            (rationalEq_multiply_congr (rationalEq_of_eq D7_00) (rationalEq_of_eq Z0_cells.andE₁))
            (rationalEq_multiply_congr (rationalEq_of_eq D7_01) (rationalEq_of_eq Z0_cells.andE₂))
          have r := qfrac_dot2_eq (Γ := Γ0) 2 1 (-1) 2 0 1 7 1 7 1
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          exact integral_congr (.eqRefl _) hc.eqSymm
            (RationalMatrixAlgebra.integral_of_rationalEq prime_7
              (RationalMatrixAlgebra.wellFormedRect_at (wellFormedRect_matMul _ _ _ _ _) h0lt2.wk.wk h0lt1.wk.wk)
              (rationalEq_trans m (rationalEq_trans c r))
              (RationalMatrixAlgebra.integral_zero (num 7) prime_7))
        · let Γ1 := (var 0 ≐ zero) :: (var 1 ≐ one) :: Δ
          have m := matMul_cell_two (Γ := Γ1) D7_seven Z0 two one one zero h1lt2.wk.wk h0lt1.wk.wk
          have c := rationalEq_add_congr (Γ := Γ1)
            (rationalEq_multiply_congr (rationalEq_of_eq D7_10) (rationalEq_of_eq Z0_cells.andE₁))
            (rationalEq_multiply_congr (rationalEq_of_eq D7_11) (rationalEq_of_eq Z0_cells.andE₂))
          have r := qfrac_dot2_eq (Γ := Γ1) 0 1 7 2 2 1 7 1 7 1
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          exact integral_congr (.eqRefl _) hc.eqSymm
            (RationalMatrixAlgebra.integral_of_rationalEq prime_7
              (RationalMatrixAlgebra.wellFormedRect_at (wellFormedRect_matMul _ _ _ _ _) h1lt2.wk.wk h0lt1.wk.wk)
              (rationalEq_trans m (rationalEq_trans c r))
              (integral_qfrac_num 7 1 (ZT.ofNat two) prime_7 (by decide) (by decide)))
      simpa only [Δ, Syn.shift, RationalMatrixAlgebra.subst_matMul, subst_D7_seven, subst_Z0,
        subst_num, PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hGoal
    exact integralRect_congr_matEq (num 7) _ _ two one prime_7
      (wellFormedRect_matMul _ _ _ _ _)
      (matMul_congr_left Z0 two two one (matMul_id_right D7_seven two two)) hRhs
  have h0lt2 : Γ ⊢[PRAAx] lt zero two := num_lt (a := 0) (b := 2) (by decide)
  have h1lt2 : Γ ⊢[PRAAx] lt one two := num_lt (a := 1) (b := 2) (by decide)
  have h0lt1 : Γ ⊢[PRAAx] lt zero one := num_lt (a := 0) (b := 1) (by decide)
  have h1lt11 : Γ ⊢[PRAAx] lt one (one + one) := lt_congr (.eqRefl one) one_add_one.eqSymm h1lt2
  have h1m1 : Γ ⊢[PRAAx] monus one one ≐ zero := Common.monus_of_eq (add_zero one).eqSymm
  have inv00 : Γ ⊢[PRAAx] rationalEq (cell D7_inv zero zero) (nfrac one two) :=
    rationalEq_trans (rationalEq_of_eq (scaleMat_at (nfrac one two) _ two two zero zero h0lt2 h0lt2))
      (rationalEq_trans
        (rationalEq_multiply_congr (rationalEq_refl _)
          (rationalEq_of_eq ((RationalBlockMatrices.hcatMat_left e1Col Z0 two one one zero zero h0lt2 h0lt1).eqTrans
            ((subMat_at (identityMat two) zero zero two one zero zero h0lt2 h0lt1).eqTrans
              ((cell_congr (.eqRefl _) (zero_add zero) (zero_add zero)).eqTrans
                (identityMat_diag two zero zero h0lt2 h0lt2 (.eqRefl zero)))))))
        (qfrac_mul_eq 1 1 1 2 1 2 (by decide) (by decide) (by decide) (by decide)))
  have inv01 : Γ ⊢[PRAAx] rationalEq (cell D7_inv zero one) (nfrac one (num 14)) :=
    rationalEq_trans (rationalEq_of_eq (scaleMat_at (nfrac one two) _ two two zero one h0lt2 h1lt2))
      (rationalEq_trans
        (rationalEq_multiply_congr (rationalEq_refl _)
          (rationalEq_of_eq ((RationalBlockMatrices.hcatMat_right e1Col Z0 two one one zero one h0lt2 (le_refl one) h1lt11).eqTrans
            ((cell_congr (.eqRefl Z0) (.eqRefl zero) h1m1).eqTrans Z0_cells.andE₁))))
        (qfrac_mul_eq 1 1 1 2 7 14 (by decide) (by decide) (by decide) (by decide)))
  have inv10 : Γ ⊢[PRAAx] rationalEq (cell D7_inv one zero) scalarZero :=
    rationalEq_trans (rationalEq_of_eq (scaleMat_at (nfrac one two) _ two two one zero h1lt2 h0lt2))
      (rationalEq_trans
        (rationalEq_multiply_congr (rationalEq_refl _)
          (rationalEq_of_eq ((RationalBlockMatrices.hcatMat_left e1Col Z0 two one one one zero h1lt2 h0lt1).eqTrans
            ((subMat_at (identityMat two) zero zero two one one zero h1lt2 h0lt1).eqTrans
              ((cell_congr (.eqRefl _) (zero_add one) (zero_add zero)).eqTrans
                (identityMat_off two one zero h1lt2 h0lt2 (num_ne (a := 1) (b := 0) (by decide))))))))
        (qfrac_mul_eq 1 0 0 2 1 1 (by decide) (by decide) (by decide) (by decide)))
  have inv11 : Γ ⊢[PRAAx] rationalEq (cell D7_inv one one) (nfrac one (num 7)) :=
    rationalEq_trans (rationalEq_of_eq (scaleMat_at (nfrac one two) _ two two one one h1lt2 h1lt2))
      (rationalEq_trans
        (rationalEq_multiply_congr (rationalEq_refl _)
          (rationalEq_of_eq ((RationalBlockMatrices.hcatMat_right e1Col Z0 two one one one one h1lt2 (le_refl one) h1lt11).eqTrans
            ((cell_congr (.eqRefl Z0) (.eqRefl one) h1m1).eqTrans Z0_cells.andE₂))))
        (qfrac_mul_eq 1 2 1 2 7 7 (by decide) (by decide) (by decide) (by decide)))
  have hInvMul : Γ ⊢[PRAAx] matEq (matMul D7_inv D7_seven two two two) (identityMat two) two two :=
    matEq_2x2_of_cells _ _
      (rationalEq_trans (matMul_cell_two D7_inv D7_seven two two zero zero h0lt2 h0lt2)
        (rationalEq_trans
          (rationalEq_add_congr
            (rationalEq_multiply_congr inv00 (rationalEq_of_eq D7_00))
            (rationalEq_multiply_congr inv01 (rationalEq_of_eq D7_10)))
          (rationalEq_trans (qfrac_dot2_eq 1 2 1 0 1 2 1 14 1 1
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (rationalEq_of_eq (identityMat_diag two zero zero h0lt2 h0lt2 (.eqRefl zero)).eqSymm))))
      (rationalEq_trans (matMul_cell_two D7_inv D7_seven two two zero one h0lt2 h1lt2)
        (rationalEq_trans
          (rationalEq_add_congr
            (rationalEq_multiply_congr inv00 (rationalEq_of_eq D7_01))
            (rationalEq_multiply_congr inv01 (rationalEq_of_eq D7_11)))
          (rationalEq_trans (qfrac_dot2_eq 1 (-1) 1 7 0 2 1 14 1 1
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (rationalEq_of_eq (identityMat_off two zero one h0lt2 h1lt2 (num_ne (a := 0) (b := 1) (by decide))).eqSymm))))
      (rationalEq_trans (matMul_cell_two D7_inv D7_seven two two one zero h1lt2 h0lt2)
        (rationalEq_trans
          (rationalEq_add_congr
            (rationalEq_multiply_congr inv10 (rationalEq_of_eq D7_00))
            (rationalEq_multiply_congr inv11 (rationalEq_of_eq D7_10)))
          (rationalEq_trans (qfrac_dot2_eq 0 2 1 0 0 1 1 7 1 1
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (rationalEq_of_eq (identityMat_off two one zero h1lt2 h0lt2 (num_ne (a := 1) (b := 0) (by decide))).eqSymm))))
      (rationalEq_trans (matMul_cell_two D7_inv D7_seven two two one one h1lt2 h1lt2)
        (rationalEq_trans
          (rationalEq_add_congr
            (rationalEq_multiply_congr inv10 (rationalEq_of_eq D7_01))
            (rationalEq_multiply_congr inv11 (rationalEq_of_eq D7_11)))
          (rationalEq_trans (qfrac_dot2_eq 0 (-1) 1 7 1 1 1 7 1 1
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (rationalEq_of_eq (identityMat_diag two one one h1lt2 h1lt2 (.eqRefl one)).eqSymm))))
  exact .andI hD7Int (.andI hD7Z_int hInvMul)

/-- **Unsupported Denominator Prime `p = 7` (`sections/rh_order.tex` line 166)**:
1. A naive zero stack `(k, e, t, g) = (0, 0, 0, 0)` violates `g + 2(k - e - t) ≤ v_7(Q₀) = -2`.
2. On the trivial identity menu `I₂`, the exact filtered row cost is `1` (attained by
   `D₇ = ((2, -1), (0, 7))`), `filteredCarryCost (k = 0) = 0`, and `filteredStackGain (k = 0) = -1`,
   meeting `v_7(Q₀) = -2` sharply with zero defect (`δ_7 = 0`). -/
theorem seven_denominator_prime_filtered_bound :
    let N : PTm n := one + one
    let Y := subMat B0 zero zero N one
    let Z := subMat B0 zero one N one
    Γ ⊢[PRAAx]
      neg (zle (ZT.ofNat zero) (value (num 7) Q0)) ⋏
      hasFullColRank (num 7) (identityMat two) two two ⋏
      ZT.eq (filteredRowCost (num 7) (identityMat two) Z0 two two one) (ZT.ofNat one) ⋏
      (filteredCarryCost (num 7) (identityMat two) Y Z two one one (ZT.ofNat zero) ≐ zero) ⋏
      ZT.eq (filteredStackGain (num 7) (identityMat two) Y Z two one one (ZT.ofNat zero))
        (- ZT.ofNat one) ⋏
      ZT.eq (ZT.ofNat zero + ZT.ofNat two *
        filteredStackGain (num 7) (identityMat two) Y Z two one one (ZT.ofNat zero))
        (value (num 7) Q0) := by
  intro N Y Z
  have hvQ7 := (B0_and_Q0_multi_prime_valuations (Γ := Γ)).andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hZeroInvalid : Γ ⊢[PRAAx] neg (zle (ZT.ofNat zero) (value (num 7) Q0)) := by
    refine .impI ?_
    have hle : (zle (ZT.ofNat zero) (value (num 7) Q0) :: Γ) ⊢[PRAAx]
        zle (ZT.ofNat zero) (- ZT.ofNat two) :=
      zle_congr (ZT.derive rfl) hvQ7.wk Prf.hyp0
    exact LeanProofs.IPRA.false_of_comb (zsl hle + 𝔞(one))
      (by simp only [zsl_def, ZT.toZ_neg, ZT.toZ_ofNat, two, one,
            LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero, map_add, map_one, map_zero]; ring)
      (nn_add (nn_zsl hle) (nn_term one)) _
  have hD7 := D7_clears_Z0_and_inverts (Γ := Γ)
  have hD7I := matMul_id_right (Γ := Γ) D7_seven two two
  have hDetD7 : Γ ⊢[PRAAx] rationalEq (determinant D7_seven two) (nfrac (num 14) one) :=
    rationalEq_trans
      (determinant_upper_2x2 (nfrac two one) (qfrac (zOfInt (-1)) one) (nfrac (num 7) one))
      (qfrac_mul_eq 2 7 14 1 1 1 (by decide) (by decide) (by decide) (by decide))
  have hv7_14 := value_nfrac (Γ := Γ) 7 14 1 1 0 2 1 prime_7 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hD7I_det := congr_value (num 7) (determinant (matMul D7_seven (identityMat two) two two two) two)
    (nfrac (num 14) one) prime_7 hv7_14.andE₁
    (rationalEq_trans (determinant_congr_matEq _ _ two hD7I) hDetD7)
  let e1Col : PTm n := subMat (identityMat two) zero zero two one
  let D7_inv : PTm n := scaleMat (nfrac one two) (hcatMat e1Col Z0 two one one) two two
  let F7 : PTm n := filteredRowBasis (num 7) (identityMat two) Z0 two two one
  let Q7 : PTm n := matMul F7 D7_inv two two two
  have hF7Int : Γ ⊢[PRAAx] integralRect (num 7) F7 two two :=
    integralRect_congr_matEq (num 7) F7
      (matMul (filteredRowBasisCoord (num 7) (identityMat two) Z0 two two one) (identityMat two) two two two)
      two two prime_7 (wellFormedRect_matMul _ _ _ _ _)
      (filteredRowBasis_eq_coord_T (num 7) (identityMat two) Z0 two two one)
      (integralRect_matMul (num 7) _ (identityMat two) two two two prime_7
        (filteredRowBasisCoord_integral (num 7) (identityMat two) Z0 two two one prime_7 (le_refl two))
        (integralRect_identityMat (num 7) two prime_7))
  have he1Int : Γ ⊢[PRAAx] integralRect (num 7) e1Col two one :=
    integralRect_subMat_zero (num 7) (identityMat two) two one two two (le_refl two)
      (num_le (a := 1) (b := 2) (by decide)) (integralRect_identityMat (num 7) two prime_7)
  have hQ7Int : Γ ⊢[PRAAx] integralRect (num 7) Q7 two two := by
    have p1 := scaleMat_mul_left (Γ := Γ) (nfrac one two) F7 (hcatMat e1Col Z0 two one one) two two two
    have hDimH : Γ ⊢[PRAAx] matMul F7 (hcatMat e1Col Z0 two one one) two two two ≐
        matMul F7 (hcatMat e1Col Z0 two one one) two two (one + one) :=
      RationalMatrixAlgebra.matMul_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) one_add_one.eqSymm
    have p2 := RationalLocalInversion.scaleMat_congr_matEq (rationalEq_refl (nfrac one two))
      (RationalMatrixAlgebra.matEq_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) one_add_one
        (matEq_trans (RationalMatrixAlgebra.matEq_of_eq hDimH)
          (matMul_hcat_right F7 e1Col Z0 two two one one)))
    have hHcatInt2 : Γ ⊢[PRAAx] integralRect (num 7)
        (hcatMat (matMul F7 e1Col two two one) (matMul F7 Z0 two two one) two one one) two two :=
      RationalMatrixAlgebra.integralRect_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) one_add_one
        (integralRect_hcatMat (num 7) _ _ two one one
          (integralRect_matMul (num 7) F7 e1Col two two one prime_7 hF7Int he1Int)
          (filteredRowBasis_clears_aux (num 7) (identityMat two) Z0 two two one prime_7))
    exact integralRect_congr_matEq (num 7) Q7 _ two two prime_7
      (wellFormedRect_matMul _ _ _ _ _) (matEq_trans p1 p2)
      (integralRect_scaleMat (num 7) (nfrac one two) _ two two prime_7
        (integral_qfrac_num 7 2 (ZT.ofNat one) prime_7 (by decide) (by decide)) hHcatInt2)
  have hSpan7 : Γ ⊢[PRAAx] matEq F7
      (matMul Q7 (matMul D7_seven (identityMat two) two two two) two two two) two two :=
    matEq_trans (matEq_symm (matMul_id_right F7 two two))
      (matEq_trans (matMul_congr_right F7 two two two (matEq_symm hD7.andE₂.andE₂))
        (matEq_trans (matEq_symm (matMul_assoc F7 D7_inv D7_seven two two two two))
          (matMul_congr_right Q7 two two two (matEq_symm hD7I))))
  have hRank7 := (RationalLocalLattice.filteredRowCost_le_of_filtered_rows (num 7) (identityMat two) Z0
    D7_seven two two one prime_7 (le_refl two) hD7.andE₁ hD7.andE₂.andE₁ hD7I_det.andE₁).andE₁
  have hRowCost7 : Γ ⊢[PRAAx] ZT.eq (filteredRowCost (num 7) (identityMat two) Z0 two two one)
      (ZT.ofNat one) :=
    ZT.derive ((ZT.toZ_eq (filteredRowCost_eq_of_basis (num 7) (identityMat two) Z0 D7_seven Q7
      two two one prime_7 (le_refl two) hD7.andE₁ hD7.andE₂.andE₁ hD7I_det.andE₁ hQ7Int hSpan7)).symm.trans
      ((ZT.toZ_eq hD7I_det.andE₂).trans (ZT.toZ_eq hv7_14.andE₂)))
  have hYeq : Γ ⊢[PRAAx] Y ≐ Y0 := by
    dsimp only [Y, Y0, N]
    ipra_congr (subMat B0 zero zero (var 0) one : PTm 1) with [one_add_one]
      using [RationalBlockMatrices.subst_subMat, subst_B0, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have hZeq : Γ ⊢[PRAAx] Z ≐ Z0 := by
    dsimp only [Z, Z0, N]
    ipra_congr (subMat B0 zero one (var 0) one : PTm 1) with [one_add_one]
      using [RationalBlockMatrices.subst_subMat, subst_B0, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have hRowCost7N : Γ ⊢[PRAAx] ZT.eq (filteredRowCost (num 7) (identityMat two) Z two (one + one) one)
      (ZT.ofNat one) :=
    ZT.derive ((ZT.toZ_eq (filteredRowCost_congr_Z_N (p := num 7) (T := identityMat two) (M := two)
      hZeq one_add_one)).trans (ZT.toZ_eq hRowCost7))
  have hNM : Γ ⊢[PRAAx] le N two := le_congr one_add_one.eqSymm (.eqRefl two) (le_refl two)
  have hRatio0Int : Γ ⊢[PRAAx] integral (num 7) (ratio (num 7) zero zero) := by
    have h1 : Γ ⊢[PRAAx] pw (num 7) zero ≐ one := pw_zero (num 7)
    have hEq : Γ ⊢[PRAAx] ratio (num 7) zero zero ≐ scalarOne := by
      unfold ratio scalarOne
      ipra_congr (normalize (ZT.ofNat (var 0)) (var 0) : PTm 1) with [h1]
        using [subst_normalize, ZT.subst_ofNat]
    exact integral_congr (.eqRefl _) hEq.eqSymm (RationalMatrixAlgebra.integral_one (num 7) prime_7)
  have hCarry7 : Γ ⊢[PRAAx] filteredCarryCost (num 7) (identityMat two) Y Z two one one (ZT.ofNat zero) ≐ zero :=
    filteredCarryCost_zero_of_scaled_TY_integral (num 7) (identityMat two) Y Z two (ZT.ofNat zero) prime_7 hNM
      (integralRect_scaleMat (num 7) (ratio (num 7) zero zero) _ two one prime_7 hRatio0Int
        (integralRect_matMul (num 7) (identityMat two) Y two N one prime_7
          (RationalMatrixAlgebra.integralRect_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) one_add_one.eqSymm
            (integralRect_identityMat (num 7) two prime_7))
          (RationalMatrixAlgebra.integralRect_congr (.eqRefl _) hYeq.eqSymm one_add_one.eqSymm (.eqRefl _)
            Y0_integral_at_7)))
  have hGain7 : Γ ⊢[PRAAx] ZT.eq
      (filteredStackGain (num 7) (identityMat two) Y Z two one one (ZT.ofNat zero)) (- ZT.ofNat one) := by
    apply ZT.derive; dsimp only [filteredStackGain]
    simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, natEq hCarry7, ZT.toZ_eq hRowCost7N]
    simp only [one, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero, map_add, map_one, map_zero]
    ring
  have hSharp7 : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat zero + ZT.ofNat two *
        filteredStackGain (num 7) (identityMat two) Y Z two one one (ZT.ofNat zero))
      (value (num 7) Q0) := by
    apply ZT.derive
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_eq hGain7, ZT.toZ_eq hvQ7,
      ZT.toZ_neg, ZT.toZ_ofNat, two, one, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
      map_add, map_one, map_zero]
    ring
  exact .andI hZeroInvalid (.andI hRank7 (.andI hRowCost7 (.andI hCarry7 (.andI hGain7 hSharp7))))

/-! ## Section 4: Prime-Range Schedule Recomputation (`p < 8`, Including `p = 3` and `p = 7`) -/

/-- Initial stack-fee schedule across `p < 8` (`T₀ = diag(1, 3)` at `p = 3`, filtered `I₂` at `p = 7`). -/
def scheduleBeforeZB : ZB :=
  ⟨condVal (isEq (var 0) (num 7)) (num 2 * fstT (var 1) * sndT (var 1)) zero,
    zero⟩

/-- Recomputed stack-fee schedule across `p < 8` after adding row `(0, 1)` to `T₀` at `p = 3`
(keeping `B₀, H₀, Q₀` and the `p = 7` stack fixed). -/
def scheduleAfterZB : ZB :=
  ⟨condVal (isEq (var 0) (num 7)) (num 2 * fstT (var 1) * sndT (var 1)) zero,
    condVal (isEq (var 0) (num 3)) (num 2 * fstT (var 1) * sndT (var 1)) zero⟩

/-- Exact valuation-floor schedule across `p < 8` (`-H S · v_p(Q₀)` on primes `p < 8`, `0` on nonprimes). -/
def exactValuationFloorZB : ZB :=
  ⟨condVal (isEq (var 0) (num 7)) (num 2 * fstT (var 1) * sndT (var 1)) zero,
    condVal (isEq (var 0) (num 3)) (num 4 * fstT (var 1) * sndT (var 1)) zero⟩

/-- **Full Multi-Prime Local-Row Recomputation & Signed Weighted Sum Comparison (`rh_order.tex` line 166)**:
Keeping `B₀ = ((6, 1/7), (3, 2/7))`, `H₀ = I₂`, and `Q₀ = 81/49` fixed across `p < 8`
(covering `p = 2, 3, 5` and the unsupported denominator prime `p = 7`), proves pointwise
`stackFee` and `valuationFee ≤ stackFee` preservation and evaluates the exact signed weighted
sums over `p < 8` (`W_before = 2 H S w_7`, `W_after = 2 H S w_7 - 2 H S w_3`,
`W_exact = 2 H S w_7 - 4 H S w_3`, `zlt W_after W_before` for `1 ≤ H, 1 ≤ S, 1 ≤ w_3`). -/
theorem two_prime_schedule_recomputation_and_sum_comparison
    (w : PTm 2) (H S xw : PTm n) :
    let hs := pairT H S
    let W_exact := (weightedNatZB w exactValuationFloorZB).sum (num 8) (pairT xw hs)
    let W_before := (weightedNatZB w scheduleBeforeZB).sum (num 8) (pairT xw hs)
    let W_after := (weightedNatZB w scheduleAfterZB).sum (num 8) (pairT xw hs)
    let w3 := inst2 w (num 3) xw
    let w7 := inst2 w (num 7) xw
    Γ ⊢[PRAAx]
      (ZT.eq (scheduleBeforeZB.val (num 3) hs)
        (stackFee H S one one zero zero zero (ZT.ofNat one) (ZT.ofNat zero) (ZT.ofNat one) (ZT.ofNat zero)) ⋏
       ZT.eq (scheduleAfterZB.val (num 3) hs)
        (stackFee H S one one zero zero zero (ZT.ofNat one) (ZT.ofNat zero) (ZT.ofNat zero) (ZT.ofNat zero)) ⋏
       ZT.eq (scheduleBeforeZB.val (num 7) hs)
        (stackFee H S one one zero zero zero (ZT.ofNat zero) (ZT.ofNat zero) (ZT.ofNat one) (ZT.ofNat zero)) ⋏
       ZT.eq (scheduleAfterZB.val (num 7) hs)
        (stackFee H S one one zero zero zero (ZT.ofNat zero) (ZT.ofNat zero) (ZT.ofNat one) (ZT.ofNat zero)) ⋏
       zle (valuationFee H S one one zero zero zero (value (num 3) Q0))
         (scheduleAfterZB.val (num 3) hs) ⋏
       zle (scheduleAfterZB.val (num 3) hs) (scheduleBeforeZB.val (num 3) hs) ⋏
       ZT.eq (valuationFee H S one one zero zero zero (value (num 7) Q0))
         (scheduleAfterZB.val (num 7) hs)) ⋏
      (ZT.eq W_exact (ZT.ofNat (two * H * S * w7) - ZT.ofNat (num 4 * H * S * w3)) ⋏
       ZT.eq W_before (ZT.ofNat (two * H * S * w7)) ⋏
       ZT.eq W_after (ZT.ofNat (two * H * S * w7) - ZT.ofNat (two * H * S * w3)) ⋏
       ZT.eq (W_before - W_after) (ZT.ofNat (two * H * S * w3)) ⋏
       zle W_exact W_after ⋏
       zle W_after W_before ⋏
       (le one H ⋏ le one S ⋏ le one w3 ⟶ zlt W_after W_before)) := by
  intro hs W_exact W_before W_after w3 w7
  have hvQ7 := (B0_and_Q0_multi_prime_valuations (Γ := Γ)).andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hFst := natEq (fst_pair (Γ := Γ) H S)
  have hSnd := natEq (snd_pair (Γ := Γ) H S)
  have evalIndicator (k c : ℕ) (j : ℕ) :
      𝔞(inst2 (condVal (isEq (var 0) (num k)) (num c * fstT (var 1) * sndT (var 1)) zero) (num j) hs) =
        if j = k then ZT.toZ Γ (ZT.ofNat (num c * H * S)) else 0 := by
    have e : inst2 (condVal (isEq (var 0) (num k)) (num c * fstT (var 1) * sndT (var 1)) zero) (num j) hs =
        condVal (isEq (num j) (num k)) (num c * fstT hs * sndT hs) zero := by
      simp only [inst2, subst_condVal, subst_isEq, PTm.subst_mul, subst_fstT, subst_sndT,
        subst_num, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e]
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl, natEq (condVal_one (Γ := Γ) (isEq_of_eq (.eqRefl (num j)))), ZT.toZ_ofNat]
      dsimp only [hs]
      simp only [LeanProofs.IPRA.Q.mk_mul, map_mul, hFst, hSnd]
    · rw [if_neg hjk, natEq (condVal_zero (Γ := Γ) (isEq_of_ne (num_ne hjk)))]
      simp only [LeanProofs.IPRA.Q.mk_zero, map_zero]
  have evalBefore (j : ℕ) :
      ZT.toZ Γ (scheduleBeforeZB.val (num j) hs) =
        if j = 7 then ZT.toZ Γ (ZT.ofNat (two * H * S)) else 0 := by
    dsimp only [scheduleBeforeZB, ZB.val, ZT.toZ]
    have e0 : inst2 (zero : PTm 2) (num j) hs = zero := by simp only [inst2, ConciseIPRA.PTm.subst_zero]
    rw [evalIndicator 7 2 j, e0]; simp only [LeanProofs.IPRA.Q.mk_zero, map_zero, sub_zero]; rfl
  have evalAfter (j : ℕ) :
      ZT.toZ Γ (scheduleAfterZB.val (num j) hs) =
        (if j = 7 then ZT.toZ Γ (ZT.ofNat (two * H * S)) else 0) -
        (if j = 3 then ZT.toZ Γ (ZT.ofNat (two * H * S)) else 0) := by
    dsimp only [scheduleAfterZB, ZB.val, ZT.toZ]
    rw [evalIndicator 7 2 j, evalIndicator 3 2 j]; rfl
  have evalExact (j : ℕ) :
      ZT.toZ Γ (exactValuationFloorZB.val (num j) hs) =
        (if j = 7 then ZT.toZ Γ (ZT.ofNat (two * H * S)) else 0) -
        (if j = 3 then ZT.toZ Γ (ZT.ofNat (num 4 * H * S)) else 0) := by
    dsimp only [exactValuationFloorZB, ZB.val, ZT.toZ]
    rw [evalIndicator 7 2 j, evalIndicator 3 4 j]; rfl
  have p1 : Γ ⊢[PRAAx] ZT.eq (scheduleBeforeZB.val (num 3) hs)
      (stackFee H S one one zero zero zero (ZT.ofNat one) (ZT.ofNat zero) (ZT.ofNat one) (ZT.ofNat zero)) := by
    apply ZT.derive; rw [evalBefore 3, if_neg (by decide : (3 : ℕ) ≠ 7)]; unfold stackFee
    simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, two, one,
      LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
      map_mul, map_add, map_one, map_zero]; ring
  have p2 : Γ ⊢[PRAAx] ZT.eq (scheduleAfterZB.val (num 3) hs)
      (stackFee H S one one zero zero zero (ZT.ofNat one) (ZT.ofNat zero) (ZT.ofNat zero) (ZT.ofNat zero)) := by
    apply ZT.derive; rw [evalAfter 3, if_neg (by decide : (3 : ℕ) ≠ 7), if_pos rfl]; unfold stackFee
    simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, two, one,
      LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
      map_mul, map_add, map_one, map_zero]; ring
  have p3 : Γ ⊢[PRAAx] ZT.eq (scheduleBeforeZB.val (num 7) hs)
      (stackFee H S one one zero zero zero (ZT.ofNat zero) (ZT.ofNat zero) (ZT.ofNat one) (ZT.ofNat zero)) := by
    apply ZT.derive; rw [evalBefore 7, if_pos rfl]; unfold stackFee
    simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, two, one,
      LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
      map_mul, map_add, map_one, map_zero]; ring
  have p4 : Γ ⊢[PRAAx] ZT.eq (scheduleAfterZB.val (num 7) hs)
      (stackFee H S one one zero zero zero (ZT.ofNat zero) (ZT.ofNat zero) (ZT.ofNat one) (ZT.ofNat zero)) := by
    apply ZT.derive; rw [evalAfter 7, if_pos rfl, if_neg (by decide : (7 : ℕ) ≠ 3)]; unfold stackFee
    simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, two, one,
      LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
      map_mul, map_add, map_one, map_zero]; ring
  have p5 : Γ ⊢[PRAAx] zle (valuationFee H S one one zero zero zero (value (num 3) Q0))
      (scheduleAfterZB.val (num 3) hs) := by
    have hfl := (three_enlarged_menu_filtered_bound (Γ := Γ) (ZT.ofNat one)).andE₂.andE₂.andE₂.andE₂.andE₂
    have hV := valuation_fee_le_stack H S one one zero zero zero
      (ZT.ofNat one) (ZT.ofNat zero) (ZT.ofNat zero) (ZT.ofNat zero) (value (num 3) Q0)
      (by
        refine LeanProofs.IPRA.zle_of_comb (zsl hfl) ?_ (nn_zsl hfl)
        rw [zsl_def]
        simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, two, one,
          LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
          map_mul, map_add, map_one, map_zero]; ring)
    exact zle_congr (ZT.derive rfl) (ZT.derive (ZT.toZ_eq p2).symm) hV
  have p6 : Γ ⊢[PRAAx] zle (scheduleAfterZB.val (num 3) hs) (scheduleBeforeZB.val (num 3) hs) := by
    refine LeanProofs.IPRA.zle_of_comb (𝔞(two * H * S)) ?_ (nn_term _)
    rw [evalBefore 3, evalAfter 3, if_neg (by decide : (3 : ℕ) ≠ 7), if_pos rfl, ZT.toZ_ofNat]; ring
  have p7 : Γ ⊢[PRAAx] ZT.eq (valuationFee H S one one zero zero zero (value (num 7) Q0))
      (scheduleAfterZB.val (num 7) hs) := by
    apply ZT.derive; rw [evalAfter 7, if_pos rfl, if_neg (by decide : (7 : ℕ) ≠ 3)]; unfold valuationFee
    simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_eq hvQ7, ZT.toZ_neg, ZT.toZ_ofNat, two, one,
      LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
      map_mul, map_add, map_one, map_zero]; ring
  have evalWeightedVal (B : ZB) (j : ℕ) :
      ZT.toZ Γ ((weightedNatZB w B).val (num j) (pairT xw hs)) =
        𝔞(inst2 w (num j) xw) * ZT.toZ Γ (B.val (num j) hs) := by
    dsimp only [weightedNatZB, Foundations.SignedNetBudget.exactWeightedZB, ZB.ofNat, ZB.val, ZT.toZ]
    have iAdd (U V : PTm 2) : inst2 (U + V) (num j) (pairT xw hs) =
        inst2 U (num j) (pairT xw hs) + inst2 V (num j) (pairT xw hs) := by
      simp only [inst2, PTm.subst_add]
    have iMul (U V : PTm 2) : inst2 (U * V) (num j) (pairT xw hs) =
        inst2 U (num j) (pairT xw hs) * inst2 V (num j) (pairT xw hs) := by
      simp only [inst2, PTm.subst_mul]
    rw [iAdd, iAdd, iMul, iMul, iMul, iMul]
    repeat rw [inst2_fstB]
    repeat rw [inst2_sndB]
    have hwP := natEq (congrInst2 w (.eqRefl (num j)) (fst_pair (Γ := Γ) xw hs))
    have hwZ : inst2 (zero : PTm 2) (num j) (fstT (pairT xw hs)) = zero := by
      simp only [inst2, ConciseIPRA.PTm.subst_zero]
    have hbP := natEq (congrInst2 B.pos (.eqRefl (num j)) (snd_pair (Γ := Γ) xw hs))
    have hbN := natEq (congrInst2 B.neg (.eqRefl (num j)) (snd_pair (Γ := Γ) xw hs))
    rw [hwZ]
    simp only [LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_zero,
      map_add, map_mul, map_zero, hwP, hbP, hbN]
    ring
  have unroll8 (B : ZB)
      (hz : ∀ j : ℕ, j < 8 → j ≠ 3 → j ≠ 7 → ZT.toZ Γ (B.val (num j) hs) = 0) :
      ZT.toZ Γ ((weightedNatZB w B).sum (num 8) (pairT xw hs)) =
        𝔞(w3) * ZT.toZ Γ (B.val (num 3) hs) + 𝔞(w7) * ZT.toZ Γ (B.val (num 7) hs) := by
    have step (k : ℕ) :
        ZT.toZ Γ ((weightedNatZB w B).sum (num (k + 1)) (pairT xw hs)) =
          ZT.toZ Γ ((weightedNatZB w B).sum (num k) (pairT xw hs)) +
            𝔞(inst2 w (num k) xw) * ZT.toZ Γ (B.val (num k) hs) := by
      have sk : (num (k + 1) : PTm n) = succ (num k) := rfl
      rw [sk, ZB.toZ_sum_succ, evalWeightedVal B k]
    have s0 : (num 0 : PTm n) = zero := rfl
    rw [step 7, step 6, step 5, step 4, step 3, step 2, step 1, step 0,
      hz 0 (by decide) (by decide) (by decide), hz 1 (by decide) (by decide) (by decide),
      hz 2 (by decide) (by decide) (by decide), hz 4 (by decide) (by decide) (by decide),
      hz 5 (by decide) (by decide) (by decide), hz 6 (by decide) (by decide) (by decide),
      s0, ZB.toZ_sum_zero (weightedNatZB w B) (pairT xw hs)]
    dsimp only [w3, w7]; ring
  have eExactSum : ZT.toZ Γ W_exact =
      ZT.toZ Γ (ZT.ofNat (two * H * S * w7) - ZT.ofNat (num 4 * H * S * w3)) := by
    dsimp only [W_exact]
    rw [unroll8 exactValuationFloorZB (fun j _ hj3 hj7 => by rw [evalExact j, if_neg hj7, if_neg hj3]; ring),
      evalExact 3, evalExact 7]
    simp only [if_neg (by decide : (3 : ℕ) ≠ 7), if_pos rfl, if_neg (by decide : (7 : ℕ) ≠ 3),
      ite_true, ite_false, ZT.toZ_sub, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul]; ring
  have eBeforeSum : ZT.toZ Γ W_before = ZT.toZ Γ (ZT.ofNat (two * H * S * w7)) := by
    dsimp only [W_before]
    rw [unroll8 scheduleBeforeZB (fun j _ _ hj7 => by rw [evalBefore j, if_neg hj7]),
      evalBefore 3, evalBefore 7]
    simp only [if_neg (by decide : (3 : ℕ) ≠ 7), if_pos rfl, ite_true, ite_false, ZT.toZ_ofNat,
      LeanProofs.IPRA.Q.mk_mul, map_mul]; ring
  have eAfterSum : ZT.toZ Γ W_after =
      ZT.toZ Γ (ZT.ofNat (two * H * S * w7) - ZT.ofNat (two * H * S * w3)) := by
    dsimp only [W_after]
    rw [unroll8 scheduleAfterZB (fun j _ hj3 hj7 => by rw [evalAfter j, if_neg hj7, if_neg hj3]; ring),
      evalAfter 3, evalAfter 7]
    simp only [if_neg (by decide : (3 : ℕ) ≠ 7), if_pos rfl, if_neg (by decide : (7 : ℕ) ≠ 3),
      ite_true, ite_false, ZT.toZ_sub, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul]; ring
  have sDiff : Γ ⊢[PRAAx] ZT.eq (W_before - W_after) (ZT.ofNat (two * H * S * w3)) :=
    ZT.derive (by rw [ZT.toZ_sub, eBeforeSum, eAfterSum]; simp only [ZT.toZ_sub]; ring)
  have sLe1 : Γ ⊢[PRAAx] zle W_exact W_after := by
    refine LeanProofs.IPRA.zle_of_comb (𝔞(two * H * S * w3)) ?_ (nn_term _)
    rw [eAfterSum, eExactSum]
    simp only [ZT.toZ_sub, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul, map_mul,
      show (two : PTm n) = num 2 from rfl, groth_num]
    push_cast; ring
  have sLe2 : Γ ⊢[PRAAx] zle W_after W_before := by
    refine LeanProofs.IPRA.zle_of_comb (𝔞(two * H * S * w3)) ?_ (nn_term _)
    rw [eBeforeSum, eAfterSum]; simp only [ZT.toZ_sub, ZT.toZ_ofNat]; ring
  have sStrict : Γ ⊢[PRAAx] le one H ⋏ le one S ⋏ le one w3 ⟶ zlt W_after W_before := by
    refine .impI ?_
    let Δ := (le one H ⋏ le one S ⋏ le one w3) :: Γ
    have hProdPos : Δ ⊢[PRAAx] le one (H * S * w3) :=
      Common.one_le_mul _ _ (Common.one_le_mul _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁) Prf.hyp0.andE₂.andE₂
    have hPosZ : Δ ⊢[PRAAx] zle (ZT.ofNat one) (ZT.ofNat (H * S * w3)) :=
      le_congr (add_zero one).eqSymm (add_zero _).eqSymm hProdPos
    have hDiffΔ : Δ ⊢[PRAAx] ZT.eq (W_before - W_after) (ZT.ofNat (two * H * S * w3)) := sDiff.wk
    unfold zlt
    refine LeanProofs.IPRA.zle_of_comb (zsl hPosZ + 𝔞(H * S * w3)) ?_
      (nn_add (nn_zsl hPosZ) (nn_term _))
    have ed := ZT.toZ_eq hDiffΔ
    simp only [zsl_def, ZT.toZ_sub, ZT.toZ_add, ZT.toZ_ofNat, two, one,
      LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
      map_mul, map_add, map_one, map_zero] at ed ⊢
    linear_combination ed
  exact .andI (.andI p1 (.andI p2 (.andI p3 (.andI p4 (.andI p5 (.andI p6 p7))))))
    (.andI (ZT.derive eExactSum) (.andI (ZT.derive eBeforeSum)
      (.andI (ZT.derive eAfterSum) (.andI sDiff (.andI sLe1 (.andI sLe2 sStrict))))))

end LeanProofs.IPRA.Analysis.RationalTwoPrimeRowTrial
