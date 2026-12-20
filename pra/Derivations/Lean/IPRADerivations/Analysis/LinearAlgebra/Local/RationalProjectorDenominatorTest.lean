import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixEntryBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerAndFischer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
import IPRADerivations.Foundations.MenuSurvivorAndSplitBudget

/-!
# Finite Adjugate, Conjugate-Place, Line, and Bounded-Menu Projector Denominator Tests

General `p`-local and number-field rational linear algebra module (outside `GRH/`, with zero
`GRH/` imports) formalizing in embedded iPRA (`Prf PRAAx`) the finite projector-denominator,
line-pairing, chain-ratio, and bounded-menu regular-twist tests of
`pra/docs/reports/grh_ipra_proof/sections/rh_reference.tex` (§§40–73):

1. **Section 1 — Prime-Independent Signed Adjugate & Metric Projector Denominator Test**:
   - `signedAdj A r := scaleMat (determinant A r) (ratInv A r) r r`: prime-independent signed
     adjugate `det(A) · A⁻¹`, shown `matEq` to `adjMat p A r` (`signedAdj_eq_adjMat`) via
     `matInv_unique` and `p`-integral whenever `A` is `p`-integral (`integralRect_signedAdj`).
   - `adjProjectorNum H C N r := C · signedAdj(Cᵀ H C) · Cᵀ · H`: prime-independent numerator
     satisfying `(det G) · metricProjector H C N r = adjProjectorNum H C N r`
     (`scaleMat_det_metricProjector`, `metricProjector_eq_symmProj`).
   - `metricProjector_scaled_integral_iff` & `metricProjector_denom_iff_adjProjectorNum`:
     for prime `p` and `det(Cᵀ H C) ≠ 0`, `p^a · metricProjector H C N r` is `p`-integral
     **if and only if** every entry of `p^a · adjProjectorNum H C N r` has `p`-adic valuation
     at least `v_p(det(Cᵀ H C))` (`sections/rh_reference.tex` eq. (68)).

2. **Section 2 — Integral Inputs, Exhibited Nonvanishing Precision, & Complement Projector**:
   - `integralRect_metricGram`, `integralRect_adjProjectorNum`: when `C` and `H` are `p`-integral,
     `G = Cᵀ H C` and `adjProjectorNum H C N r` are `p`-integral and `0 ≤ v_p(det G)`.
   - `det_nonzero_and_val_le_of_not_atLeast_succ`: an exhibited finite-precision check
     `d ≢ 0 (mod p^{e+1})` (`neg (atLeast p (ZT.ofNat (succ e)) d)`) constructively implies both
     `nonzero d` and `v_p(d) ≤ e`.
   - `metricProjector_denom_of_exhibited_precision` & `metricProjector_and_complement_denom_of_exhibited_le`:
     replaces `v_p(det G)` by an exhibited upper bound `e`; when `C, H` are `p`-integral and
     `e ≤ a`, both `p^a · P_C` and `p^a · (I - P_C)` are `p`-integral with no entrywise test.

3. **Section 3 — Conjugate-Place `∗`-Hermitian Number-Field Projector Denominator Test**:
   - `hermitianGramK`, `hermitianGramNorm`: over a rational `∗`-field `(E, uAlg, C_star, h)`
     with trace pairing `H_Q = traceForm T₀ H_K v h` and `K`-linear subspace basis `V`,
     constructs the conjugate-place `K`-Gram matrix `V* H_K V` (`V* = starAdjoint T₀ V v w h`)
     and its field norm `N_{K/ℚ}(det_K(V* H_K V))`.
   - `traceForm_metricProjector_denom_iff_algNorm`: proves
     `v_p(det_ℚ(Vᵀ H_Q V)) = w · v_p(det T₀) + v_p(N_{K/ℚ}(det_K(V* H_K V)))` and characterizes
     `p`-integrality of `p^a · metricProjector H_Q V (v*h) (w*h)` directly by the global
     number-field norm valuation threshold (reducing to `v_p(N_{K/ℚ}(det_K(V* H_K V)))` when
     `v_p(det T₀) = 0`, `traceForm_metricProjector_denom_unramified_iff`).

4. **Section 4 — Scalar Rank-One Line Projector & Line Pairing Denominator Criterion**:
   - `lineRankOneNum H u N := u · (uᵀ H)` and `lineProjector H u N := (uᵀ H u)⁻¹ · u uᵀ H`.
   - `metricProjector_one_eq_lineProjector` & `lineProjector_denom_iff_quadForm`:
     identifies the `1`-column `metricProjector H u N one` with `lineProjector H u N` whenever
     `quadForm H u N ≠ 0`, proving `p^a · lineProjector H u N` is `p`-integral **if and only if**
     every entry of `p^a · (u uᵀ H)` has valuation at least `v_p(uᵀ H u)`.

5. **Section 5 — Auxiliary Threshold Budget & Decidable Bounded-Menu Regular-Twist Compiler**:
   - `auxiliary_threshold_budget`: embeds `(v - r)(2 x₁² b² + b) = (v - r)(2 x₁² b + 1) b`
     and the `3 v U` total budget bound (`sections/rh_reference.tex` lines 60–64).
   - `atLeastFailBit`, `matrixAtLeastFailCount`, `atLeastFailBit_eq_zero_iff`,
     `matrixAtLeastFailCount_eq_zero_iff`, `metricProjector_denom_iff_failCount_zero`,
     `lineProjector_denom_iff_failCount_zero`, and `regular_twist_menu_survivor`:
     compiles `atLeast`, `2D` matrix valuation bounds, projector denominators, line denominators,
     and signed ratio bounds into pure primitive-recursive `PTm` failure counters feeding directly
     into `MenuSurvivorAndSplitBudget` to select a twist `< M` passing all `K` local tests.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalProjectorDenominatorTest

open_ipra
open LeanProofs.IPRA (one two inst2 subst_inst2 congrInst2 sumF sum_zero sum_succ'
  sum_zero_of_bounded sum_zero_elim deriveNat natEq sl nn_sl sl_def le_of_comb
  nn_add)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.MenuSurvivorAndSplitBudget
  (firstMenuSurvivor menuTestFailCount menuSurvivorCount menuConditionedFailCount
   sequential_menu_survivor_cascade bounded_menu_survivor_of_failure_sum_lt)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply recode subst_multiply multiply_guard)
open RationalDivision (reciprocal subst_reciprocal multiply_one_left multiply_one_right
  multiply_zero_right multiply_reciprocal_right multiply_reciprocal_left
  rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode
  rationalEq_multiply_congr rationalEq_zero_of_zabs_eq_zero)
open RationalDeterminantPrimeIntegral (integral subst_integral determinant_integral)
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value ratio subst_ratio
  value_ratio congr_value value_multiply)
open RationalPrimeValuationOrder (atLeast_mono atLeast_congr_bound atLeast_zero_of_integral
  atLeast_of_rationalEq_zero atLeast_multiply integral_ratio_zero
  zle_refl zle_trans zle_congr nonzero_of_rationalEq nzBit subst_nzBit)
open RationalMatrixAlgebra (cell_congr identityMat subst_identityMat identityMat_at
  condVal_one condVal_zero isEq_self isEq_of_ne
  wellFormedRect wellFormedRect_at wellFormedRect_matMul wellFormedRect_identityMat
  integralRect integralRect_intro integralRect_at integralRect_congr_matEq
  integralRect_matMul integralRect_identityMat integral_of_rationalEq subst_integralRect
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans subst_matEq
  matMul subst_matMul matMul_congr_left matMul_congr_right matMul_assoc
  matMul_id_left matMul_id_right subst_up_shift subst_succ_eq_shift
  determinant_congr_matEq determinant_matMul)
open RationalBlockTriangular (integralRect_matAdd integralRect_matNeg)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at wellFormedRect_scaleMat
  scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_one
  integralRect_scaleMat ratSmithInv subst_ratSmithInv ratSmithInv_mul_right ratSmithInv_mul_left)
open RationalLocalOptimalCarry (integralRect_transpose transpose_congr_matEq transpose_matMul)
open RationalLocalExceptional (matInv_unique adjMat subst_adjMat adjMat_mul_right adjMat_mul_left
  integralRect_adjMat scaled_inv_sandwich_integral_iff symmProj symmProj_den_iff_adj_div)
open RationalLocalTiltingDescent (scaleMat_sub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right ratInv_mul_left
  quadForm subst_quadForm)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq
  metricGram subst_metricGram metricProjector subst_metricProjector
  metricComplementProjector subst_metricComplementProjector)
open RationalLoewnerAndFischer (determinant_one)
open RationalStarAlgebraTraceForm (regRep algNorm basisTraceGram subst_basisTraceGram
  traceForm subst_traceForm starAdjoint subst_starAdjoint determinant_traceForm isStarAlg)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockHermitian
  blockAlgDetCoords determinant_eq_algNorm_blockAlgDet val_determinant_eq_val_algNorm
  val_determinant_traceForm_blockAlgMat traceForm_pullback_blockHermitian)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem integralRect_matSub (p A B M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) (hB : Γ ⊢[PRAAx] integralRect p B M N) :
    Γ ⊢[PRAAx] integralRect p (matSub A B M N) M N :=
  integralRect_matAdd p A _ M N hp hA (integralRect_matNeg p B M N hp hB)

private theorem eq_zero_of_le_zero {x : PTm n} (h : Γ ⊢[PRAAx] le x zero) :
    Γ ⊢[PRAAx] x ≐ zero :=
  (monus_zero x).eqSymm.eqTrans h

-- Retain the simplification rules available to clients of the projector tests.
attribute [simp] subst_ztShift inst_ztShift ztShift_value ztShift_ofNat subst_matEntryAtLeast

/-! ## Section 1: Prime-Independent Signed Adjugate & Metric Projector Denominator Test -/

/-- Prime-independent signed adjugate `(det A) · A⁻¹` (`r × r`), computed via `ratInv`. -/
def signedAdj (A r : PTm n) : PTm n :=
  scaleMat (determinant A r) (ratInv A r) r r

ipra_subst signedAdj [subst_scaleMat, subst_determinant, subst_ratInv]

/-- Prime-independent projector numerator `C · signedAdj(Cᵀ H C) · Cᵀ · H` (`N × N`),
equal to `det(Cᵀ H C) · metricProjector H C N r`. -/
def adjProjectorNum (H C N r : PTm n) : PTm n :=
  matMul (matMul (matMul C (signedAdj (metricGram H C N r) r) N r r) (transpose C N r) N r N)
    H N N N

ipra_subst adjProjectorNum [subst_matMul, subst_signedAdj, subst_metricGram, subst_transpose]

/-- Uniqueness bridge between prime-independent `ratInv` and `p`-local Smith inverse `ratSmithInv`. -/
theorem ratInv_eq_ratSmithInv (p A r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant A r)) :
    Γ ⊢[PRAAx] matEq (ratInv A r) (ratSmithInv p A r) r r :=
  matInv_unique A (ratInv A r) (ratSmithInv p A r) r
    (ratInv_mul_left A r hdet) (ratSmithInv_mul_right p A r hp hdet)

/-- Prime-independent `signedAdj A r` agrees entrywise (`matEq`) with `adjMat p A r` at every
prime `p`. -/
theorem signedAdj_eq_adjMat (p A r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant A r)) :
    Γ ⊢[PRAAx] matEq (signedAdj A r) (adjMat p A r) r r :=
  scaleMat_congr_matEq (rationalEq_refl (determinant A r)) (ratInv_eq_ratSmithInv p A r hp hdet)

/-- Adjugate identities `A · signedAdj A = (det A) I_r` and `signedAdj A · A = (det A) I_r`. -/
theorem signedAdj_mul_both (A r : PTm n)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant A r)) :
    Γ ⊢[PRAAx]
      matEq (matMul A (signedAdj A r) r r r) (scaleMat (determinant A r) (identityMat r) r r) r r ⋏
      matEq (matMul (signedAdj A r) A r r r) (scaleMat (determinant A r) (identityMat r) r r) r r :=
  .andI
    (matEq_trans (scaleMat_mul_left (determinant A r) A (ratInv A r) r r r)
      (scaleMat_congr_matEq (rationalEq_refl _) (ratInv_mul_right A r hdet)))
    (matEq_trans (scaleMat_mul_right (determinant A r) (ratInv A r) A r r r)
      (scaleMat_congr_matEq (rationalEq_refl _) (ratInv_mul_left A r hdet)))

/-- Whenever `A` (`r × r`) is `p`-integral with `det A ≠ 0`, `signedAdj A r` is `p`-integral. -/
theorem integralRect_signedAdj (p A r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A r r)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant A r)) :
    Γ ⊢[PRAAx] integralRect p (signedAdj A r) r r :=
  integralRect_congr_matEq p (signedAdj A r) (adjMat p A r) r r hp
    (wellFormedRect_scaleMat (determinant A r) (ratInv A r) r r)
    (signedAdj_eq_adjMat p A r hp hdet)
    (integralRect_adjMat p A r hp hA hdet)

/-- Exact adjugate clearing identity: `(det G) · metricProjector H C N r = adjProjectorNum H C N r`
for `G = metricGram H C N r = Cᵀ H C`. -/
theorem scaleMat_det_metricProjector (H C N r : PTm n) :
    let G := metricGram H C N r
    Γ ⊢[PRAAx] matEq (scaleMat (determinant G r) (metricProjector H C N r) N N)
      (adjProjectorNum H C N r) N N := by
  intro G
  have h := scaleMat_mul_left (Γ := Γ) (determinant G r) C (ratInv G r) N r r
  have hCt := matEq_trans (matMul_congr_left (transpose C N r) N r N h)
    (scaleMat_mul_right _ _ _ _ _ _)
  exact matEq_symm (matEq_trans (matMul_congr_left H N N N hCt) (scaleMat_mul_right _ _ _ _ _ _))

/-- Equivalence between prime-independent `metricProjector H C N r` and `symmProj p C H N r`. -/
theorem metricProjector_eq_symmProj (p H C N r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdetG : Γ ⊢[PRAAx] nonzero (determinant (metricGram H C N r) r)) :
    Γ ⊢[PRAAx] matEq (metricProjector H C N r) (symmProj p C H N r) N N := by
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_
  exact matMul_congr_left _ _ _ _ (matMul_congr_right _ _ _ _ (ratInv_eq_ratSmithInv p _ r hp hdetG))

/-- Equivalence between `adjProjectorNum H C N r` and `C · adjMat p G r · (Cᵀ H)`. -/
theorem adjProjectorNum_eq_adjMat_sandwich (p H C N r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdetG : Γ ⊢[PRAAx] nonzero (determinant (metricGram H C N r) r)) :
    let G := metricGram H C N r
    let CtH := matMul (transpose C N r) H r N N
    Γ ⊢[PRAAx] matEq (adjProjectorNum H C N r)
      (matMul (matMul C (adjMat p G r) N r r) CtH N r N) N N := by
  intro G CtH
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_
  exact matMul_congr_left CtH N r N (matMul_congr_right C N r r (signedAdj_eq_adjMat p G r hp hdetG))

/-- **General Scaled Metric Projector Integrality Criterion (`sections/rh_reference.tex` §66)**:
For any prime `p`, scalar `s` (e.g. `s = ratio p a b` for signed exponent `a - b`), and subspace
`C` (`N × r`) with `det(Cᵀ H C) ≠ 0`, `s · metricProjector H C N r` is `p`-integral **if and only if**
every entry of `s · adjProjectorNum H C N r` has `p`-adic valuation at least `v_p(det(Cᵀ H C))`. -/
theorem metricProjector_scaled_integral_iff (p s H C N r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hdetG : Γ ⊢[PRAAx] nonzero (determinant (metricGram H C N r) r)) :
    let G := metricGram H C N r
    Γ ⊢[PRAAx] Fm.iff
      (integralRect p (scaleMat s (metricProjector H C N r) N N) N N)
      (matEntryAtLeast p (value p (determinant G r))
        (scaleMat s (adjProjectorNum H C N r) N N) N N) := by
  intro G
  exact integralRect_scaleMat_iff_matEntryAtLeast s hp hdetG
    (matEq_symm (scaleMat_det_metricProjector H C N r))

/-- **Necessary-and-Sufficient Prime-Independent Projector Denominator Test
(`sections/rh_reference.tex` lines 66–70, eq. (68))**:
`metricProjector H C N r` has `p`-denominator at most `p^a` (i.e. `p^a · P_C` is `p`-integral)
**if and only if** every entry of `p^a · adjProjectorNum H C N r` has `p`-adic valuation at least
`v_p(det(Cᵀ H C))`. -/
theorem metricProjector_denom_iff_adjProjectorNum (p H C N r a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hdetG : Γ ⊢[PRAAx] nonzero (determinant (metricGram H C N r) r)) :
    let G := metricGram H C N r
    Γ ⊢[PRAAx] Fm.iff
      (integralRect p (scaleMat (ratio p a zero) (metricProjector H C N r) N N) N N)
      (matEntryAtLeast p (value p (determinant G r))
        (scaleMat (ratio p a zero) (adjProjectorNum H C N r) N N) N N) :=
  metricProjector_scaled_integral_iff p (ratio p a zero) H C N r hp hdetG

/-! ## Section 2: Integral Inputs, Exhibited Nonvanishing Precision, & Complement Projector -/

/-- When `C` (`N × r`) and `H` (`N × N`) are `p`-integral, `G = metricGram H C N r` is `p`-integral
and `0 ≤ v_p(det G)` whenever `det G ≠ 0`. -/
theorem integralRect_metricGram (p H C N r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hH : Γ ⊢[PRAAx] integralRect p H N N)
    (hC : Γ ⊢[PRAAx] integralRect p C N r) :
    let G := metricGram H C N r
    Γ ⊢[PRAAx] integralRect p G r r ⋏
      (nonzero (determinant G r) ⟶ zle (ZT.ofNat zero) (value p (determinant G r))) := by
  intro G
  have hCt : Γ ⊢[PRAAx] integralRect p (transpose C N r) r N :=
    integralRect_transpose p C N r hC
  have hG : Γ ⊢[PRAAx] integralRect p G r r :=
    integralRect_matMul p (matMul (transpose C N r) H r N N) C r N r hp
      (integralRect_matMul p (transpose C N r) H r N N hp hCt hH) hC
  have hDetInt : Γ ⊢[PRAAx] integral p (determinant G r) :=
    determinant_integral p G r hp (RationalMatrixAlgebra.integralMatrix_of_integralRect hG)
  exact .andI hG (atLeast_zero_of_integral hp hDetInt)

/-- When `C` and `H` are `p`-integral and `det(Cᵀ H C) ≠ 0`, `adjProjectorNum H C N r` is
`p`-integral. -/
theorem integralRect_adjProjectorNum (p H C N r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hH : Γ ⊢[PRAAx] integralRect p H N N)
    (hC : Γ ⊢[PRAAx] integralRect p C N r)
    (hdetG : Γ ⊢[PRAAx] nonzero (determinant (metricGram H C N r) r)) :
    Γ ⊢[PRAAx] integralRect p (adjProjectorNum H C N r) N N := by
  let G := metricGram H C N r
  have hG := (integralRect_metricGram p H C N r hp hH hC).andE₁
  have hAdj := integralRect_signedAdj p G r hp hG hdetG
  have hCt := integralRect_transpose p C N r hC
  exact integralRect_matMul p _ H N N N hp
    (integralRect_matMul p _ (transpose C N r) N r N hp
      (integralRect_matMul p C (signedAdj G r) N r r hp hC hAdj) hCt) hH

/-- **Exhibited Nonvanishing Precision Bound (`sections/rh_reference.tex` line 70)**:
If `d` is provably not divisible by `p^{e+1}` (`neg (atLeast p (ZT.ofNat (succ e)) d)`),
then `d` is constructively `nonzero` and `v_p(d) ≤ e`. -/
theorem det_nonzero_and_val_le_of_not_atLeast_succ (p d e : PTm n)
    (hNot : Γ ⊢[PRAAx] neg (atLeast p (ZT.ofNat (succ e)) d)) :
    Γ ⊢[PRAAx] nonzero d ⋏ zle (value p d) (ZT.ofNat e) := by
  refine .andI ?_ ?_
  · refine OrderTactics.one_le_of_ne_zero (.impI (hNot.wk.impE ?_))
    exact atLeast_of_rationalEq_zero p d _ (rationalEq_zero_of_zabs_eq_zero Prf.hyp0)
  · let lhs := (value p d).pos + zero
    let rhs := e + (value p d).neg
    refine .orE (lt_or_le rhs lhs) ?_ Prf.hyp0
    exact .botE _ (hNot.wk.impE (.impI
      (le_congr (succ_add e (value p d).neg).eqSymm (.eqRefl lhs) Prf.hyp1)))

/-- **Exhibited-Precision Projector Denominator Test (`sections/rh_reference.tex` line 70)**:
Given an exhibited nonvanishing check `det(Cᵀ H C) ≢ 0 (mod p^{e+1})` and entrywise valuation
`≥ e` on `p^a · adjProjectorNum H C N r`, `p^a · metricProjector H C N r` is `p`-integral. -/
theorem metricProjector_denom_of_exhibited_precision (p H C N r a e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hExh : Γ ⊢[PRAAx] neg (atLeast p (ZT.ofNat (succ e)) (determinant (metricGram H C N r) r)))
    (hEntries : Γ ⊢[PRAAx] matEntryAtLeast p (ZT.ofNat e)
      (scaleMat (ratio p a zero) (adjProjectorNum H C N r) N N) N N) :
    Γ ⊢[PRAAx] nonzero (determinant (metricGram H C N r) r) ⋏
      integralRect p (scaleMat (ratio p a zero) (metricProjector H C N r) N N) N N := by
  let G := metricGram H C N r
  have hDet := det_nonzero_and_val_le_of_not_atLeast_succ p (determinant G r) e hExh
  have hMono := matEntryAtLeast_mono hDet.andE₂ hEntries
  exact .andI hDet.andE₁
    ((metricProjector_denom_iff_adjProjectorNum p H C N r a hp hDet.andE₁).iffMpr hMono)

/-- **Test-Free Integral-Input Corollary (`sections/rh_reference.tex` line 70)**:
When `C` and `H` are `p`-integral, `det(Cᵀ H C) ≢ 0 (mod p^{e+1})`, and `e ≤ a`, both
`p^a · metricProjector H C N r` and `p^a · metricComplementProjector H C N r` (`I - P_C`)
are automatically `p`-integral with no congruence test on entries. -/
theorem metricProjector_and_complement_denom_of_exhibited_le (p H C N r a e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hH : Γ ⊢[PRAAx] integralRect p H N N)
    (hC : Γ ⊢[PRAAx] integralRect p C N r)
    (hExh : Γ ⊢[PRAAx] neg (atLeast p (ZT.ofNat (succ e)) (determinant (metricGram H C N r) r)))
    (hea : Γ ⊢[PRAAx] le e a) :
    Γ ⊢[PRAAx]
      integralRect p (scaleMat (ratio p a zero) (metricProjector H C N r) N N) N N ⋏
      integralRect p (scaleMat (ratio p a zero) (metricComplementProjector H C N r) N N) N N := by
  let G := metricGram H C N r
  have hDet := det_nonzero_and_val_le_of_not_atLeast_succ p (determinant G r) e hExh
  have hAdjInt := integralRect_adjProjectorNum p H C N r hp hH hC hDet.andE₁
  have hEntries := matEntryAtLeast_mono (ZT.ofNat_le hea)
    (matEntryAtLeast_ratio_scaleMat_of_integral a hp hAdjInt)
  have hProjInt := (metricProjector_denom_of_exhibited_precision p H C N r a e hp hExh hEntries).andE₂
  have hIdInt : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p a zero) (identityMat N) N N) N N :=
    integralRect_scaleMat p (ratio p a zero) (identityMat N) N N hp
      (integral_ratio_zero p a hp) (integralRect_identityMat p N hp)
  have hSub := scaleMat_sub (Γ := Γ) (ratio p a zero) (identityMat N) (metricProjector H C N r) N N
  exact .andI hProjInt (integralRect_congr_matEq p _ _ N N hp (wellFormedRect_scaleMat _ _ _ _)
    hSub (integralRect_matSub p _ _ N N hp hIdInt hProjInt))

/-! ## Section 3: Conjugate-Place `∗`-Hermitian Number-Field Projector Denominator Test -/

/-- Conjugate-place `K`-Hermitian Gram matrix `V* · H_K · V` (`(w*h) × (w*h)`), where
`V* = starAdjoint (basisTraceGram E C_star h) V v w h` explicitly applies the `∗`-involution `C_star`
(`sections/rh_reference.tex` line 70: *"Include the conjugate place in the construction of `C*`"*). -/
def hermitianGramK (E C_star H_K V v w h : PTm n) : PTm n :=
  matMul (starAdjoint (basisTraceGram E C_star h) V v w h)
    (matMul H_K V (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)

/-- Global number-field norm `N_{K/ℚ}(det_K(V* H_K V))` of the `K`-Hermitian Gram determinant. -/
def hermitianGramNorm (E uAlg C_star H_K V v w h : PTm n) : PTm n :=
  algNorm E h (blockAlgDetCoords uAlg (hermitianGramK E C_star H_K V v w h) w h)

/-- **Conjugate-Place `∗`-Hermitian Number-Field Projector Denominator Equivalence
(`sections/rh_reference.tex` line 70)**:
Over a rational `∗`-field `(E, uAlg, C_star, h)` with trace pairing
`H_Q := traceForm T₀ H_K v h` (`T₀ = basisTraceGram E C_star h`) and `K`-linear column matrix `V`,
whenever `N_{K/ℚ}(det_K(V* H_K V)) ≠ 0`:
1. `det_ℚ(Vᵀ H_Q V) ≠ 0` and
   `v_p(det_ℚ(Vᵀ H_Q V)) = w · v_p(det T₀) + v_p(N_{K/ℚ}(det_K(V* H_K V)))`,
2. `p^a · metricProjector H_Q V (v*h) (w*h)` is `p`-integral **if and only if** every entry of
   `p^a · adjProjectorNum H_Q V (v*h) (w*h)` has `p`-adic valuation at least
   `w · v_p(det T₀) + v_p(N_{K/ℚ}(det_K(V* H_K V)))`. -/
theorem traceForm_metricProjector_denom_iff_algNorm (p E uAlg C_star H_K V v w h a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C_star h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C_star h) h))
    (hHK : Γ ⊢[PRAAx] isBlockHermitian E uAlg C_star v h H_K)
    (hV : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v w h V)
    (hNormNZ : Γ ⊢[PRAAx] nonzero (hermitianGramNorm E uAlg C_star H_K V v w h)) :
    let T₀ := basisTraceGram E C_star h
    let H_Q := traceForm T₀ H_K v h
    let G_Q := metricGram H_Q V (v * h) (w * h)
    let N_K := hermitianGramNorm E uAlg C_star H_K V v w h
    let thresh := ZT.ofNat w * value p (determinant T₀ h) + value p N_K
    Γ ⊢[PRAAx]
      (nonzero (determinant G_Q (w * h)) ⋏
        ZT.eq (value p (determinant G_Q (w * h))) thresh) ⋏
      Fm.iff
        (integralRect p (scaleMat (ratio p a zero) (metricProjector H_Q V (v * h) (w * h))
          (v * h) (v * h)) (v * h) (v * h))
        (matEntryAtLeast p thresh
          (scaleMat (ratio p a zero) (adjProjectorNum H_Q V (v * h) (w * h))
            (v * h) (v * h)) (v * h) (v * h)) := by
  intro T₀ H_Q G_Q N_K thresh
  let G_K := hermitianGramK E C_star H_K V v w h
  have hPull := traceForm_pullback_blockHermitian E uAlg C_star v w h H_K V hS hT hHK hV
  have hGKAlg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg w w h G_K := hPull.andE₂.andE₁.andE₁
  have hDetGKEq : Γ ⊢[PRAAx] rationalEq (determinant G_K (w * h)) N_K :=
    determinant_eq_algNorm_blockAlgDet E uAlg G_K w h hF hh hGKAlg
  have hDetGKNZ : Γ ⊢[PRAAx] nonzero (determinant G_K (w * h)) :=
    nonzero_of_rationalEq hNormNZ hDetGKEq
  have hValTF := val_determinant_traceForm_blockAlgMat p E uAlg T₀ G_K w h hp hF hh hT hGKAlg hDetGKNZ
  have hDetGQEq : Γ ⊢[PRAAx]
      rationalEq (determinant G_Q (w * h)) (determinant (traceForm T₀ G_K w h) (w * h)) :=
    determinant_congr_matEq G_Q (traceForm T₀ G_K w h) (w * h) hPull.andE₁
  have hCongrVal := congr_value p (determinant G_Q (w * h))
    (determinant (traceForm T₀ G_K w h) (w * h)) hp hValTF.andE₁ hDetGQEq
  have hValEq : Γ ⊢[PRAAx] ZT.eq (value p (determinant G_Q (w * h))) thresh :=
    ZT.derive ((ZT.toZ_eq hCongrVal.andE₂).trans (ZT.toZ_eq hValTF.andE₂))
  have hBase := metricProjector_denom_iff_adjProjectorNum p H_Q V (v * h) (w * h) a hp hCongrVal.andE₁
  let B := scaleMat (ratio p a zero) (adjProjectorNum H_Q V (v * h) (w * h)) (v * h) (v * h)
  exact .andI (.andI hCongrVal.andE₁ hValEq)
    (hBase.iffTrans (matEntryAtLeast_iff_of_congr hp hValEq (matEq_refl B _ _)))

/-- At unramified primes (`v_p(det T₀) = 0`), the conjugate-place `∗`-Hermitian projector
denominator threshold reduces directly to `v_p(N_{K/ℚ}(det_K(V* H_K V)))`. -/
theorem traceForm_metricProjector_denom_unramified_iff (p E uAlg C_star H_K V v w h a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C_star h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C_star h) h))
    (hTunram : Γ ⊢[PRAAx] ZT.eq (value p (determinant (basisTraceGram E C_star h) h)) (ZT.ofNat zero))
    (hHK : Γ ⊢[PRAAx] isBlockHermitian E uAlg C_star v h H_K)
    (hV : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v w h V)
    (hNormNZ : Γ ⊢[PRAAx] nonzero (hermitianGramNorm E uAlg C_star H_K V v w h)) :
    let H_Q := traceForm (basisTraceGram E C_star h) H_K v h
    let N_K := hermitianGramNorm E uAlg C_star H_K V v w h
    Γ ⊢[PRAAx] Fm.iff
      (integralRect p (scaleMat (ratio p a zero) (metricProjector H_Q V (v * h) (w * h))
        (v * h) (v * h)) (v * h) (v * h))
      (matEntryAtLeast p (value p N_K)
        (scaleMat (ratio p a zero) (adjProjectorNum H_Q V (v * h) (w * h))
          (v * h) (v * h)) (v * h) (v * h)) := by
  intro H_Q N_K
  let T₀ := basisTraceGram E C_star h
  let thresh := ZT.ofNat w * value p (determinant T₀ h) + value p N_K
  let B := scaleMat (ratio p a zero) (adjProjectorNum H_Q V (v * h) (w * h)) (v * h) (v * h)
  have hMain := (traceForm_metricProjector_denom_iff_algNorm p E uAlg C_star H_K V v w h a
    hp hF hS hh hT hHK hV hNormNZ).andE₂
  have hThreshEq : Γ ⊢[PRAAx] ZT.eq thresh (value p N_K) := by
    apply ZT.derive
    dsimp only [thresh]
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
    rw [ZT.toZ_eq hTunram]
    simp only [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero]
    ring
  exact hMain.iffTrans (matEntryAtLeast_iff_of_congr hp hThreshEq (matEq_refl B _ _))

/-! ## Section 4: Scalar Rank-One Line Projector & Line Pairing Denominator Criterion -/

/-- Scalar rank-one numerator `u · (uᵀ H)` (`N × N`) for a column vector `u` (`N × 1`). -/
def lineRankOneNum (H u N : PTm n) : PTm n :=
  matMul u (matMul (transpose u N one) H one N N) N one N

ipra_subst lineRankOneNum [subst_matMul, subst_transpose]

/-- Rank-one orthogonal line projector `(uᵀ H u)⁻¹ · (u uᵀ H)` (`N × N`). -/
def lineProjector (H u N : PTm n) : PTm n :=
  scaleMat (reciprocal (quadForm H u N)) (lineRankOneNum H u N) N N

ipra_subst lineProjector [subst_scaleMat, subst_reciprocal, subst_quadForm, subst_lineRankOneNum]

private theorem matEq_one_by_one (S : PTm n) :
    Γ ⊢[PRAAx] matEq S (scaleMat (cell S zero zero) (identityMat one) one one) one one := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [subst_rationalEq, subst_scaleMat, subst_cell, subst_identityMat, one]
  have hi0 := eq_zero_of_le_zero (Order.le_of_lt_succ hi)
  have hj0 := eq_zero_of_le_zero (Order.le_of_lt_succ hj)
  have hId := RationalMatrixAlgebra.identityMat_diag one _ _ hi hj (hi0.eqTrans hj0.eqSymm)
  exact RationalMatrixAlgebra.rationalEq_of_lookups (cell_congr (.eqRefl _) hi0 hj0)
    ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans
      ((multiply_congr (.eqRefl _) hId).eqTrans (multiply_one_right _)))
    (rationalEq_symm (rationalEq_recode _))

/-- Equivalence between `1`-column `metricProjector H u N one` and `lineProjector H u N`, and
between `adjProjectorNum H u N one` and `(uᵀ H u)`-free `lineRankOneNum H u N`. -/
theorem metricProjector_one_eq_lineProjector (H u N : PTm n)
    (hq : Γ ⊢[PRAAx] nonzero (quadForm H u N)) :
    let G := metricGram H u N one
    let q := quadForm H u N
    Γ ⊢[PRAAx]
      nonzero (determinant G one) ⋏
      (rationalEq (determinant G one) q ⋏
        (matEq (adjProjectorNum H u N one) (lineRankOneNum H u N) N N ⋏
          matEq (metricProjector H u N one) (lineProjector H u N) N N)) := by
  intro G q
  have hDetOne : Γ ⊢[PRAAx] rationalEq (determinant G one) q := determinant_one G
  have hDetNZ : Γ ⊢[PRAAx] nonzero (determinant G one) :=
    nonzero_of_rationalEq hq hDetOne
  have hScaled : Γ ⊢[PRAAx] matEq (scaleMat q (ratInv G one) one one) (identityMat one) one one := by
    refine matEq_trans ?_ (ratInv_mul_right G one hDetNZ)
    refine matEq_symm (matEq_trans (matMul_congr_left _ _ _ _ (matEq_one_by_one G)) ?_)
    exact matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left _ _ _))
  have hSignedAdjOne : Γ ⊢[PRAAx] matEq (signedAdj G one) (identityMat one) one one :=
    matEq_trans (scaleMat_congr_matEq hDetOne (matEq_refl _ _ _)) hScaled
  have hAdjNum : Γ ⊢[PRAAx] matEq (adjProjectorNum H u N one) (lineRankOneNum H u N) N N := by
    refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_
    exact matMul_congr_left _ _ _ _ (matEq_trans
      (matMul_congr_right u N one one hSignedAdjOne) (matMul_id_right u N one))
  have hProjEq : Γ ⊢[PRAAx] matEq (metricProjector H u N one) (lineProjector H u N) N N := by
    refine RationalLocalInversion.matEq_scaleMat_reciprocal hq ?_
    exact matEq_trans (scaleMat_congr_matEq (rationalEq_symm hDetOne) (matEq_refl _ _ _))
      (matEq_trans (scaleMat_det_metricProjector H u N one) hAdjNum)
  exact .andI hDetNZ (.andI hDetOne (.andI hAdjNum hProjEq))

/-- **Necessary-and-Sufficient Scalar Rank-One Line Projector Denominator Criterion
(`sections/rh_reference.tex` lines 49 & 70)**:
For `quadForm H u N ≠ 0`, `p^a · lineProjector H u N` is `p`-integral **if and only if**
every entry of `p^a · (u uᵀ H)` has `p`-adic valuation at least `v_p(uᵀ H u)`. -/
theorem lineProjector_denom_iff_quadForm (p H u N a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] nonzero (quadForm H u N)) :
    Γ ⊢[PRAAx] Fm.iff
      (integralRect p (scaleMat (ratio p a zero) (lineProjector H u N) N N) N N)
      (matEntryAtLeast p (value p (quadForm H u N))
        (scaleMat (ratio p a zero) (lineRankOneNum H u N) N N) N N) := by
  exact integralRect_scaleMat_iff_matEntryAtLeast (ratio p a zero) hp hq
    (matEq_symm (RationalLocalInversion.scaleMat_reciprocal hq
      (matEq_refl (lineProjector H u N) N N)))

/-! ## Section 5: Auxiliary Threshold Budget & Decidable Bounded-Menu Regular-Twist Compiler -/

/-- **Auxiliary Span Threshold Identity & `3 v U` Chain-Scalar-Completion Budget
(`sections/rh_reference.tex` lines 60–64)**:
1. Exact factorization `(v ∸ r) (2 x₁² b² + b) = (v ∸ r) (K + 1) b` for `K = 2 x₁² b`,
2. When `(v ∸ r) (K + 1) ≤ v` and `b ≤ U`, `(v ∸ r) (2 x₁² b² + b) ≤ v U` and adding `2 v U`
   (chain + completion) consumes at most `3 v U`. -/
theorem auxiliary_threshold_budget (v r x₁ b U : PTm n) :
    let K := two * x₁ * x₁ * b
    let auxCost := (PTm.monus v r) * (two * x₁ * x₁ * b * b + b)
    Γ ⊢[PRAAx]
      (auxCost ≐ (PTm.monus v r) * (K + one) * b) ⋏
      (le ((PTm.monus v r) * (K + one)) v ⋏ le b U ⟶
        le auxCost (v * U) ⋏ le (auxCost + two * v * U) ((succ two) * v * U)) := by
  intro K auxCost
  have hFact : Γ ⊢[PRAAx] auxCost ≐ (PTm.monus v r) * (K + one) * b := by
    dsimp only [auxCost, K]
    ipra_ring
  refine .andI hFact ?_
  ipra_enter [h] with [hFact]
  have hAux := le_congr hFact.eqSymm (.eqRefl _) (Common.mul_le_mul h.andE₁ h.andE₂)
  exact .andI hAux (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (two * v * U) hAux))

/-- Primitive-recursive `{0, 1}` failure indicator for `atLeast p k x`:
equals `0` iff `nonzero x ⟶ zle k (value p x)`, and `1` iff `nonzero x` and `value p x < k`. -/
def atLeastFailBit (p : PTm n) (k : ZT n) (x : PTm n) : PTm n :=
  nzBit (zabs (numeratorOf x)) *
    nzBit (PTm.monus (k.pos + (value p x).neg) ((value p x).pos + k.neg))

@[simp] theorem subst_atLeastFailBit {m : ℕ} (σ : Fin n → PTm m) (p : PTm n) (k : ZT n) (x : PTm n) :
    Syn.subst σ (atLeastFailBit p k x) =
      atLeastFailBit (Syn.subst σ p) (k.subst σ) (Syn.subst σ x) := by
  have hvp : Syn.subst σ (value p x).pos = (value (Syn.subst σ p) (Syn.subst σ x)).pos :=
    congrArg ZT.pos (subst_value σ p x)
  have hvn : Syn.subst σ (value p x).neg = (value (Syn.subst σ p) (Syn.subst σ x)).neg :=
    congrArg ZT.neg (subst_value σ p x)
  have hnum : Syn.subst σ (zabs (numeratorOf x)) = zabs (numeratorOf (Syn.subst σ x)) := by
    rw [subst_zabs, subst_numeratorOf]
  simp only [atLeastFailBit, ZT.subst, PTm.subst_mul, subst_nzBit, hnum,
    PTm.subst_monus, PTm.subst_add, hvp, hvn]

private theorem congr_atLeastFailBit {p p' : PTm n} {k k' : ZT n} {x x' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hkp : Γ ⊢[PRAAx] k.pos ≐ k'.pos)
    (hkn : Γ ⊢[PRAAx] k.neg ≐ k'.neg) (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] atLeastFailBit p k x ≐ atLeastFailBit p' k' x' := by
  ipra_congr (atLeastFailBit (var 0) ⟨var 1, var 2⟩ (var 3) : PTm 4)
    with [hp, hkp, hkn, hx] using [subst_atLeastFailBit, ZT.subst]

/-- Exact soundness of `atLeastFailBit`: `atLeastFailBit p k x ≐ zero ↔ atLeast p k x`. -/
theorem atLeastFailBit_eq_zero_iff (p : PTm n) (k : ZT n) (x : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (atLeastFailBit p k x ≐ zero) (atLeast p k x) := by
  let a : PTm n := zabs (numeratorOf x)
  let m : PTm n := PTm.monus (k.pos + (value p x).neg) ((value p x).pos + k.neg)
  refine .andI ?_ ?_
  · ipra_enter [hBit, hNz]
    have hm := (one_mul (nzBit m)).eqSymm.eqTrans
      ((congrMul (Common.sg_of_one_le (a := a) hNz).eqSymm (.eqRefl _)).eqTrans hBit)
    ipra_cases (zero_or_succ m) as [hz, hs] with [hm]
    · exact hz
    · exact succ_ne_zero' _ ((Signum.sg_succ _).eqSymm.eqTrans
        ((Common.congrSg hs.eqSymm).eqTrans hm))
  · ipra_enter [hAt]
    ipra_cases (zero_or_succ a) as [hz, hs] with [hAt]
    · exact (congrMul ((Common.congrSg hz).eqTrans Signum.sg_zero) (.eqRefl _)).eqTrans (zero_mul _)
    · have hNz := le_congr (.eqRefl one) hs.eqSymm (Order.succ_le_succ (zero_le _))
      have hm : _ ⊢[PRAAx] m ≐ zero := hAt.impE hNz
      exact (congrMul (.eqRefl _) ((Common.congrSg hm).eqTrans Signum.sg_zero)).eqTrans (mul_zero _)

/-- Packed `1`-cell parameter `p ⊕ (k.pos ⊕ (k.neg ⊕ B))` for row/matrix failure sums. -/
private def packAtLeastParam (p : PTm n) (k : ZT n) (B Q : PTm n) : PTm n :=
  pairT p (pairT k.pos (pairT k.neg (pairT B Q)))

/-- Inner column-sum body `(j, i ⊕ param) ↦ atLeastFailBit p k (cell B i j)`. -/
def rowAtLeastFailBody : PTm 2 :=
  let i := fstT (var 1)
  let par := sndT (var 1)
  let p := fstT par
  let kp := fstT (sndT par)
  let kn := fstT (sndT (sndT par))
  let B := fstT (sndT (sndT (sndT par)))
  atLeastFailBit p ⟨kp, kn⟩ (cell B i (var 0))

/-- Outer row-sum body `(i, param) ↦ ∑_{j < Q} atLeastFailBit p k (cell B i j)`. -/
def matAtLeastFailRowBody : PTm 2 :=
  let Q := sndT (sndT (sndT (sndT (var 1))))
  ap2 (sumF rowAtLeastFailBody) Q (pairT (var 0) (var 1))

/-- Primitive-recursive `2D` failure counter
`∑_{i < P} ∑_{j < Q} atLeastFailBit p k (cell B i j)` for `matEntryAtLeast p k B P Q`. -/
def matrixAtLeastFailCount (p : PTm n) (k : ZT n) (B P Q : PTm n) : PTm n :=
  ap2 (sumF matAtLeastFailRowBody) P (packAtLeastParam p k B Q)

@[simp] theorem subst_matrixAtLeastFailCount {m : ℕ} (σ : Fin n → PTm m)
    (p : PTm n) (k : ZT n) (B P Q : PTm n) :
    Syn.subst σ (matrixAtLeastFailCount p k B P Q) =
      matrixAtLeastFailCount (Syn.subst σ p) (k.subst σ)
        (Syn.subst σ B) (Syn.subst σ P) (Syn.subst σ Q) := by
  simp only [matrixAtLeastFailCount, packAtLeastParam, ZT.subst, subst_ap2, subst_pairT]

private theorem subst_packAtLeastParam {m : ℕ} (σ : Fin n → PTm m)
    (p : PTm n) (k : ZT n) (B Q : PTm n) :
    Syn.subst σ (packAtLeastParam p k B Q) =
      packAtLeastParam (Syn.subst σ p) (k.subst σ) (Syn.subst σ B) (Syn.subst σ Q) := by
  simp only [packAtLeastParam, ZT.subst, subst_pairT]

private theorem inst2_rowAtLeastFailBody (p : PTm n) (k : ZT n) (B Q i j : PTm n) :
    Γ ⊢[PRAAx] inst2 rowAtLeastFailBody j (pairT i (packAtLeastParam p k B Q)) ≐
      atLeastFailBit p k (cell B i j) := by
  simp only [inst2, rowAtLeastFailBody, packAtLeastParam, subst_atLeastFailBit, ZT.subst, subst_cell,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine congr_atLeastFailBit ?_ ?_ ?_ (cell_congr ?_ ?_ (.eqRefl _)) <;>
    ipra_rw* [fst_pair, snd_pair] using [subst_fstT, subst_sndT]

private theorem inst2_matAtLeastFailRowBody (p : PTm n) (k : ZT n) (B Q i : PTm n) :
    Γ ⊢[PRAAx] inst2 matAtLeastFailRowBody i (packAtLeastParam p k B Q) ≐
      ap2 (sumF rowAtLeastFailBody) Q (pairT i (packAtLeastParam p k B Q)) := by
  simp only [inst2, matAtLeastFailRowBody, packAtLeastParam, subst_ap2, subst_pairT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_rw* [snd_pair] using [subst_ap2, subst_sndT]

/-- **Exact 2D Matrix Valuation-Bound Reflection (`sections/rh_reference.tex` lines 68–73)**:
`matrixAtLeastFailCount p k B P Q ≐ zero` **if and only if** `matEntryAtLeast p k B P Q`. -/
theorem matrixAtLeastFailCount_eq_zero_iff (p : PTm n) (k : ZT n) (B P Q : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (matrixAtLeastFailCount p k B P Q ≐ zero) (matEntryAtLeast p k B P Q) := by
  refine .andI ?_ ?_
  · ipra_enter [h]
    unfold matEntryAtLeast
    ipra_enter [hi, hj] with [h] using [subst_matrixAtLeastFailCount, subst_atLeast, subst_cell]
    ipra_scope [i, j] _ Δ shifting [p, B, Q]
    let k' := ztShift (ztShift k)
    have hRow := (inst2_matAtLeastFailRowBody (Γ := Δ) p' k' B' Q' i).eqSymm.eqTrans
      (sum_zero_elim matAtLeastFailRowBody h hi)
    have hCell := (inst2_rowAtLeastFailBody (Γ := Δ) p' k' B' Q' i j).eqSymm.eqTrans
      (sum_zero_elim rowAtLeastFailBody hRow hj)
    exact (atLeastFailBit_eq_zero_iff _ _ _).iffMp hCell
  · ipra_enter [h]
    unfold matrixAtLeastFailCount
    ipra_sum_zero [hi] with [h] using [subst_matEntryAtLeast, subst_packAtLeastParam]
    refine (inst2_matAtLeastFailRowBody _ _ _ _ _).eqTrans ?_
    ipra_sum_zero [hj] with [h, hi] using [subst_matEntryAtLeast, subst_packAtLeastParam, subst_pairT]
    exact (inst2_rowAtLeastFailBody _ _ _ _ _ _).eqTrans
      ((atLeastFailBit_eq_zero_iff _ _ _).iffMpr (matEntryAtLeast_elim h hi hj))

/-- **Primitive-Recursive Projector Denominator Test (`sections/rh_reference.tex` lines 66–73)**:
`p^a · metricProjector H C N r` is `p`-integral **if and only if** the single primitive-recursive
`PTm` term `matrixAtLeastFailCount p (value p (determinant G r)) (scaleMat (ratio p a zero) (adjProjectorNum H C N r) N N) N N`
evaluates to `zero`. -/
theorem metricProjector_denom_iff_failCount_zero (p H C N r a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hdetG : Γ ⊢[PRAAx] nonzero (determinant (metricGram H C N r) r)) :
    let G := metricGram H C N r
    Γ ⊢[PRAAx] Fm.iff
      (integralRect p (scaleMat (ratio p a zero) (metricProjector H C N r) N N) N N)
      (matrixAtLeastFailCount p (value p (determinant G r))
        (scaleMat (ratio p a zero) (adjProjectorNum H C N r) N N) N N ≐ zero) := by
  intro G
  exact (metricProjector_denom_iff_adjProjectorNum p H C N r a hp hdetG).iffTrans
    (matrixAtLeastFailCount_eq_zero_iff _ _ _ _ _).iffSymm

/-- **Primitive-Recursive Scalar Line Projector Denominator Test (`sections/rh_reference.tex` lines 49 & 70)**:
`p^a · lineProjector H u N` is `p`-integral **if and only if**
`matrixAtLeastFailCount p (value p (quadForm H u N)) (scaleMat (ratio p a zero) (lineRankOneNum H u N) N N) N N ≐ zero`. -/
theorem lineProjector_denom_iff_failCount_zero (p H u N a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] nonzero (quadForm H u N)) :
    Γ ⊢[PRAAx] Fm.iff
      (integralRect p (scaleMat (ratio p a zero) (lineProjector H u N) N N) N N)
      (matrixAtLeastFailCount p (value p (quadForm H u N))
        (scaleMat (ratio p a zero) (lineRankOneNum H u N) N N) N N ≐ zero) := by
  exact (lineProjector_denom_iff_quadForm p H u N a hp hq).iffTrans
    (matrixAtLeastFailCount_eq_zero_iff _ _ _ _ _).iffSymm

/-- Combined single-twist failure count for the three simultaneous local twist properties
of `sections/rh_reference.tex` lines 41–50 at a fixed prime `p`, subspace `(H, C, N, r, a_sub)`,
trivial-lift line `(u, a_line)`, auxiliary norm `N_aux` (coprime to `p`: `0 ≤ v_p(N_aux)` and
`0 ≤ v_p(1/N_aux)`), and signed ratio `R_tw` (`v_p(R_tw) ≥ -e_tw`):
equals `0` iff all four properties hold simultaneously! -/
def regularTwistFailureSum (p H C N r a_sub u a_line N_aux R_tw e_tw : PTm n) : PTm n :=
  let G := metricGram H C N r
  (atLeastFailBit p (ZT.ofNat zero) N_aux +
    atLeastFailBit p (ZT.ofNat zero) (reciprocal N_aux)) +
  (atLeastFailBit p ⟨zero, e_tw⟩ R_tw +
    (matrixAtLeastFailCount p (value p (determinant G r))
        (scaleMat (ratio p a_sub zero) (adjProjectorNum H C N r) N N) N N +
      matrixAtLeastFailCount p (value p (quadForm H u N))
        (scaleMat (ratio p a_line zero) (lineRankOneNum H u N) N N) N N))

/-- **Simultaneous Regular-Twist Certification from Zero Failure Sum (`sections/rh_reference.tex` lines 41–50)**:
Whenever `regularTwistFailureSum ... ≐ zero` (with `N_aux ≠ 0`, `det(Cᵀ H C) ≠ 0`, `uᵀ H u ≠ 0`),
all four local regular-twist obligations hold simultaneously:
1. Auxiliary norm `p`-unit coprimality: `v_p(N_aux) = 0`,
2. Signed ratio valuation bound: `atLeast p (-e_tw) R_tw`,
3. Subspace projector denominator bound: `p^{a_sub} · metricProjector H C N r` is `p`-integral,
4. Line projector denominator bound: `p^{a_line} · lineProjector H u N` is `p`-integral. -/
theorem regularTwistFailureSum_eq_zero_certifies
    (p H C N r a_sub u a_line N_aux R_tw e_tw : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hAuxNZ : Γ ⊢[PRAAx] nonzero N_aux)
    (hdetG : Γ ⊢[PRAAx] nonzero (determinant (metricGram H C N r) r))
    (hq : Γ ⊢[PRAAx] nonzero (quadForm H u N))
    (hZero : Γ ⊢[PRAAx] regularTwistFailureSum p H C N r a_sub u a_line N_aux R_tw e_tw ≐ zero) :
    Γ ⊢[PRAAx]
      ZT.eq (value p N_aux) (ZT.ofNat zero) ⋏
      (atLeast p ⟨zero, e_tw⟩ R_tw ⋏
        (integralRect p (scaleMat (ratio p a_sub zero) (metricProjector H C N r) N N) N N ⋏
          integralRect p (scaleMat (ratio p a_line zero) (lineProjector H u N) N N) N N)) := by
  have hAux := Common.add_eq_zero_left hZero
  have hRest := Common.add_eq_zero_right hZero
  have hProj := Common.add_eq_zero_right hRest
  have hAtAux := ((atLeastFailBit_eq_zero_iff p (ZT.ofNat zero) N_aux).iffMp
    (Common.add_eq_zero_left hAux)).impE hAuxNZ
  have hRecNZ := RationalDivision.reciprocal_nonzero N_aux hAuxNZ
  have hAtRec := ((atLeastFailBit_eq_zero_iff p (ZT.ofNat zero) (reciprocal N_aux)).iffMp
    (Common.add_eq_zero_right hAux)).impE hRecNZ
  have hValRec := RationalPrimeValuationOrder.value_reciprocal p N_aux hp hAuxNZ
  have hValLe0 : Γ ⊢[PRAAx] zle (value p N_aux) (ZT.ofNat zero) := by
    have hNegGe0 : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (- value p N_aux) :=
      zle_congr (ZT.derive rfl) hValRec.andE₂ hAtRec
    exact le_congr (add_comm zero (value p N_aux).pos) (add_comm (value p N_aux).neg zero) hNegGe0
  have hAuxVal0 : Γ ⊢[PRAAx] ZT.eq (value p N_aux) (ZT.ofNat zero) :=
    RationalPrimeValuationOrder.zle_antisymm hValLe0 hAtAux
  have hRatio := (atLeastFailBit_eq_zero_iff p ⟨zero, e_tw⟩ R_tw).iffMp (Common.add_eq_zero_left hRest)
  have hSubProj := (metricProjector_denom_iff_failCount_zero p H C N r a_sub hp hdetG).iffMpr
    (Common.add_eq_zero_left hProj)
  have hLineProj := (lineProjector_denom_iff_failCount_zero p H u N a_line hp hq).iffMpr
    (Common.add_eq_zero_right hProj)
  exact .andI hAuxVal0 (.andI hRatio (.andI hSubProj hLineProj))

/-- **Joint Bounded-Menu Regular-Twist Selection (`sections/rh_reference.tex` lines 40–50 & 72–73)**:
For any coded menu of `M` candidate twists and `K` compiled local/ratio/projector/line tests
`bad(i ⊕ t, x)` (for instance instances of `atLeastFailBit` and `matrixAtLeastFailCount` across
lift powers `j < K`), if test `i < K` fails on at most `B(i, y)` menu entries and
`∑_{i < K} B(i, y) < M`, then `s := firstMenuSurvivor bad K M x < M` satisfies `bad(i ⊕ s, x) = 0`
simultaneously for all `i < K`, with at least `M ∸ ∑_{i < K} B(i, y) ≥ 1` surviving twists. -/
theorem regular_twist_menu_survivor (bad B : PTm 2) (K M x y : PTm n)
    (hBounds : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      le (menuTestFailCount bad (var 0) (Syn.shift M) (Syn.shift x))
        (inst2 B (var 0) (Syn.shift y))))
    (hSumLt : Γ ⊢[PRAAx] lt (ap2 (sumF B) K y) M) :
    let totalBound := ap2 (sumF B) K y
    let surv := menuSurvivorCount bad K M x
    let s := firstMenuSurvivor bad K M x
    Γ ⊢[PRAAx]
      le (PTm.monus M totalBound) surv ⋏
      (le one surv ⋏
        (lt s M ⋏
          Fm.all (lt (var 0) (Syn.shift K) ⟶
            inst2 bad (pairT (var 0) (Syn.shift s)) (Syn.shift x) ≐ zero))) :=
  bounded_menu_survivor_of_failure_sum_lt bad B K M x y hBounds hSumLt

end LeanProofs.IPRA.Analysis.RationalProjectorDenominatorTest
