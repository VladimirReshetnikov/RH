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

private theorem fin_succ_zero {k : ℕ} : Fin.succ (0 : Fin (k + 1)) = (1 : Fin (k + 1 + 1)) := rfl
private theorem up_inst_zero (a : PTm n) : Syn.up (Syn.inst a) (0 : Fin (n + 1 + 1)) = var 0 := rfl
private theorem up_inst_one (a : PTm n) :
    Syn.up (Syn.inst a) (1 : Fin (n + 1 + 1)) = Syn.shift a := rfl
private theorem up2_one {l : ℕ} (σ : Fin n → PTm l) :
    Syn.up (Syn.up σ) (1 : Fin (n + 1 + 1)) = var 1 := rfl

private theorem matMul_congr_matEq {A A' B B' M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M K) (hB : Γ ⊢[PRAAx] matEq B B' K N) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (matMul A' B' M K N) M N :=
  matEq_trans (matMul_congr_left B M K N hA) (matMul_congr_right A' M K N hB)

private theorem integralRect_matSub (p A B M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) (hB : Γ ⊢[PRAAx] integralRect p B M N) :
    Γ ⊢[PRAAx] integralRect p (matSub A B M N) M N :=
  integralRect_matAdd p A _ M N hp hA (integralRect_matNeg p B M N hp hB)

private theorem eq_zero_of_le_zero {x : PTm n} (h : Γ ⊢[PRAAx] le x zero) :
    Γ ⊢[PRAAx] x ≐ zero :=
  (monus_zero x).eqSymm.eqTrans h

private theorem congr_fst {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  simpa only [inst2, subst_fstT, Syn.subst_var, Matrix.cons_val_zero] using
    congrInst2 (fstT (var 0)) h (.eqRefl zero)

private theorem congr_snd {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  simpa only [inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero] using
    congrInst2 (sndT (var 0)) h (.eqRefl zero)

private theorem nzBit_zero' : Γ ⊢[PRAAx] nzBit (zero : PTm n) ≐ zero :=
  Signum.sg_zero

private theorem nzBit_succ' (t : PTm n) : Γ ⊢[PRAAx] nzBit (succ t) ≐ one :=
  Signum.sg_succ t

/-- Variable shift on signed integers `ZT`. -/
def ztShift {m : ℕ} (z : ZT m) : ZT (m + 1) :=
  ⟨Syn.shift z.pos, Syn.shift z.neg⟩

@[simp] private theorem subst_ztShift {k l : ℕ} (σ : Fin k → PTm l) (z : ZT k) :
    (ztShift z).subst (Syn.up σ) = ztShift (z.subst σ) := by
  simp only [ztShift, ZT.subst, subst_up_shift]

@[simp] private theorem inst_ztShift {k : ℕ} (a : PTm k) (z : ZT k) :
    (ztShift z).subst (Syn.inst a) = z := by
  simp only [ztShift, ZT.subst, Syn.subst_inst_shift]

@[simp] private theorem ztShift_value {k : ℕ} (p x : PTm k) :
    ztShift (value p x) = value (Syn.shift p) (Syn.shift x) :=
  subst_value (fun i => var i.succ) p x

@[simp] private theorem ztShift_ofNat {k : ℕ} (a : PTm k) :
    ztShift (ZT.ofNat a) = ZT.ofNat (Syn.shift a) := by
  simp only [ztShift, ZT.ofNat, Syn.shift, ConciseIPRA.PTm.subst_zero]

/-- Universal matrix entrywise `p`-adic valuation bound formula
`∀ i < P, ∀ j < Q, atLeast p s (cell B i j)`. -/
def matEntryAtLeast (p : PTm n) (s : ZT n) (B P Q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift P) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
      atLeast (Syn.shift (Syn.shift p))
        (ztShift (ztShift s))
        (cell (Syn.shift (Syn.shift B)) (var 1) (var 0))))

@[simp] private theorem subst_matEntryAtLeast {l : ℕ} (σ : Fin n → PTm l)
    (p : PTm n) (s : ZT n) (B P Q : PTm n) :
    (matEntryAtLeast p s B P Q).subst σ =
      matEntryAtLeast (Syn.subst σ p) (ZT.subst σ s)
        (Syn.subst σ B) (Syn.subst σ P) (Syn.subst σ Q) := by
  simp only [matEntryAtLeast, Fm.subst_all, Fm.subst_imp, subst_lt, subst_atLeast,
    subst_cell, subst_ztShift, Syn.subst_var, Syn.up_zero, subst_up_shift, up2_one,
    subst_succ_eq_shift]

private theorem matEntryAtLeast_intro (p : PTm n) (s : ZT n) (B P Q : PTm n)
    (h : (lt (var 0) (Syn.shift (Syn.shift Q)) :: lt (var 1) (Syn.shift (Syn.shift P)) ::
      (Γ.map Fm.shift).map Fm.shift) ⊢[PRAAx]
      atLeast (Syn.shift (Syn.shift p)) (ztShift (ztShift s))
        (cell (Syn.shift (Syn.shift B)) (var 1) (var 0))) :
    Γ ⊢[PRAAx] matEntryAtLeast p s B P Q := by
  unfold matEntryAtLeast
  refine .allI (.impI (.allI (.impI ?_)))
  have hctx : (lt (var 0) (Syn.shift (Syn.shift Q)) ::
      (lt (var 0) (Syn.shift P) :: Γ.map Fm.shift).map Fm.shift) =
    (lt (var 0) (Syn.shift (Syn.shift Q)) :: lt (var 1) (Syn.shift (Syn.shift P)) ::
      (Γ.map Fm.shift).map Fm.shift) := by
    simp only [List.map_cons, Fm.shift, subst_lt, Syn.subst_var, fin_succ_zero, Syn.shift]
  rwa [hctx]

private theorem matEntryAtLeast_elim {p : PTm n} {s : ZT n} {B P Q i j : PTm n}
    (h : Γ ⊢[PRAAx] matEntryAtLeast p s B P Q)
    (hi : Γ ⊢[PRAAx] lt i P) (hj : Γ ⊢[PRAAx] lt j Q) :
    Γ ⊢[PRAAx] atLeast p s (cell B i j) := by
  have h1 : Γ ⊢[PRAAx] lt i P ⟶
      .all (lt (var 0) (Syn.shift Q) ⟶
        atLeast (Syn.shift p) (ztShift s)
          (cell (Syn.shift B) (Syn.shift i) (var 0))) := by
    simpa only [matEntryAtLeast, Fm.subst_imp, Fm.subst_all, subst_lt, subst_atLeast,
      subst_ztShift, inst_ztShift, subst_cell, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift, Syn.up_zero, subst_up_shift, up_inst_zero, up_inst_one,
      subst_succ_eq_shift] using h.allE i
  have h2 : Γ ⊢[PRAAx] lt j Q ⟶ atLeast p s (cell B i j) := by
    simpa only [Fm.subst_imp, subst_lt, subst_atLeast, inst_ztShift, subst_cell,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using (h1.impE hi).allE j
  exact h2.impE hj

private theorem matEntryAtLeast_congr_matEq_bound {p : PTm n} {s t : ZT n} {A B P Q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hst : Γ ⊢[PRAAx] ZT.eq s t)
    (hAB : Γ ⊢[PRAAx] matEq A B P Q)
    (hA : Γ ⊢[PRAAx] matEntryAtLeast p s A P Q) :
    Γ ⊢[PRAAx] matEntryAtLeast p t B P Q := by
  refine matEntryAtLeast_intro p t B P Q ?_
  let p₂ := Syn.shift (Syn.shift p)
  let s₂ := ztShift (ztShift s)
  let t₂ := ztShift (ztShift t)
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let P₂ := Syn.shift (Syn.shift P); let Q₂ := Syn.shift (Syn.shift Q)
  let Δ := lt (var 0) Q₂ :: lt (var 1) P₂ :: (Γ.map Fm.shift).map Fm.shift
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, subst_prime, Syn.shift] using hp.shift.shift.wk.wk
  have hst₂ : Δ ⊢[PRAAx] ZT.eq t₂ s₂ := by
    have htmp : Δ ⊢[PRAAx] ZT.eq s₂ t₂ := by
      simpa only [Δ, s₂, t₂, ztShift, ZT.eq, Fm.shift, Fm.subst_eq, PTm.subst_add, Syn.shift]
        using hst.shift.shift.wk.wk
    exact ZT.derive (ZT.toZ_eq htmp).symm
  have hAB₂ : Δ ⊢[PRAAx] matEq A₂ B₂ P₂ Q₂ := by
    simpa only [Δ, A₂, B₂, P₂, Q₂, Fm.shift, subst_matEq, Syn.shift] using hAB.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] matEntryAtLeast p₂ s₂ A₂ P₂ Q₂ := by
    have hEqS : ZT.subst (fun i => var i.succ) (ZT.subst (fun i => var i.succ) s) = s₂ := rfl
    have htmp := hA.shift.shift.wk (ψ := lt (var 1) P₂) |>.wk (ψ := lt (var 0) Q₂)
    have heqA : ((matEntryAtLeast p s A P Q).shift).shift = matEntryAtLeast p₂ s₂ A₂ P₂ Q₂ := by
      simp only [Fm.shift, subst_matEntryAtLeast, hEqS]; rfl
    rwa [heqA] at htmp
  have hCellA := matEntryAtLeast_elim hA₂ Prf.hyp1 Prf.hyp0
  have hCellB := floor_of_equal p₂ (cell B₂ (var 1) (var 0)) (cell A₂ (var 1) (var 0)) s₂ hp₂
    (rationalEq_symm (matEq_at hAB₂ Prf.hyp1 Prf.hyp0)) hCellA
  exact atLeast_congr_bound hst₂ hCellB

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
  let d := determinant G r
  let Kinv := ratInv G r
  have s1 : Γ ⊢[PRAAx] matEq
      (matMul C (signedAdj G r) N r r)
      (scaleMat d (matMul C Kinv N r r) N r) N r :=
    scaleMat_mul_left d C Kinv N r r
  have s2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul C (signedAdj G r) N r r) (transpose C N r) N r N)
      (scaleMat d (matMul (matMul C Kinv N r r) (transpose C N r) N r N) N N) N N :=
    matEq_trans (matMul_congr_left (transpose C N r) N r N s1)
      (scaleMat_mul_right d (matMul C Kinv N r r) (transpose C N r) N r N)
  have s3 : Γ ⊢[PRAAx] matEq
      (adjProjectorNum H C N r)
      (scaleMat d (metricProjector H C N r) N N) N N :=
    matEq_trans (matMul_congr_left H N N N s2)
      (scaleMat_mul_right d (matMul (matMul C Kinv N r r) (transpose C N r) N r N) H N N N)
  exact matEq_symm s3

/-- Equivalence between prime-independent `metricProjector H C N r` and `symmProj p C H N r`. -/
theorem metricProjector_eq_symmProj (p H C N r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdetG : Γ ⊢[PRAAx] nonzero (determinant (metricGram H C N r) r)) :
    Γ ⊢[PRAAx] matEq (metricProjector H C N r) (symmProj p C H N r) N N := by
  let G := metricGram H C N r
  have hInv : Γ ⊢[PRAAx] matEq (ratInv G r) (ratSmithInv p G r) r r :=
    ratInv_eq_ratSmithInv p G r hp hdetG
  have s1 : Γ ⊢[PRAAx] matEq (metricProjector H C N r)
      (matMul (matMul C (ratInv G r) N r r) (matMul (transpose C N r) H r N N) N r N) N N :=
    matMul_assoc (matMul C (ratInv G r) N r r) (transpose C N r) H N r N N
  have s2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul C (ratInv G r) N r r) (matMul (transpose C N r) H r N N) N r N)
      (symmProj p C H N r) N N :=
    matMul_congr_left (matMul (transpose C N r) H r N N) N r N
      (matMul_congr_right C N r r hInv)
  exact matEq_trans s1 s2

/-- Equivalence between `adjProjectorNum H C N r` and `C · adjMat p G r · (Cᵀ H)`. -/
theorem adjProjectorNum_eq_adjMat_sandwich (p H C N r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdetG : Γ ⊢[PRAAx] nonzero (determinant (metricGram H C N r) r)) :
    let G := metricGram H C N r
    let CtH := matMul (transpose C N r) H r N N
    Γ ⊢[PRAAx] matEq (adjProjectorNum H C N r)
      (matMul (matMul C (adjMat p G r) N r r) CtH N r N) N N := by
  intro G CtH
  have s1 : Γ ⊢[PRAAx] matEq (adjProjectorNum H C N r)
      (matMul (matMul C (signedAdj G r) N r r) CtH N r N) N N :=
    matMul_assoc (matMul C (signedAdj G r) N r r) (transpose C N r) H N r N N
  have s2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul C (signedAdj G r) N r r) CtH N r N)
      (matMul (matMul C (adjMat p G r) N r r) CtH N r N) N N :=
    matMul_congr_left CtH N r N (matMul_congr_right C N r r (signedAdj_eq_adjMat p G r hp hdetG))
  exact matEq_trans s1 s2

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
  let CtH := matMul (transpose C N r) H r N N
  have hBase : Γ ⊢[PRAAx] Fm.iff
      (integralRect p (scaleMat s (symmProj p C H N r) N N) N N)
      (matEntryAtLeast p (value p (determinant G r))
        (scaleMat s (matMul (matMul C (adjMat p G r) N r r) CtH N r N) N N) N N) := by
    have hEqV : ztShift (ztShift (value p (determinant G r))) =
        value (Syn.shift (Syn.shift p)) (determinant (Syn.shift (Syn.shift G)) (Syn.shift (Syn.shift r))) := by
      simp only [ztShift_value, Syn.shift, subst_determinant]
    have hGdef : G = matMul CtH C r N r := by
      simp only [G, CtH, metricGram]
    unfold matEntryAtLeast symmProj
    rw [hEqV, hGdef]
    exact scaled_inv_sandwich_integral_iff p s C (matMul CtH C r N r) CtH N r N hp hdetG
  have hProjEq : Γ ⊢[PRAAx]
      matEq (scaleMat s (metricProjector H C N r) N N) (scaleMat s (symmProj p C H N r) N N) N N :=
    scaleMat_congr_matEq (rationalEq_refl s) (metricProjector_eq_symmProj p H C N r hp hdetG)
  have hAdjEq : Γ ⊢[PRAAx]
      matEq (scaleMat s (adjProjectorNum H C N r) N N)
        (scaleMat s (matMul (matMul C (adjMat p G r) N r r) CtH N r N) N N) N N :=
    scaleMat_congr_matEq (rationalEq_refl s) (adjProjectorNum_eq_adjMat_sandwich p H C N r hp hdetG)
  let vg : ZT n := value p (determinant G r)
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ1 : List (Fm PTm n) := integralRect p (scaleMat s (metricProjector H C N r) N N) N N :: Γ
    have hSymInt := integralRect_congr_matEq p
      (scaleMat s (symmProj p C H N r) N N) (scaleMat s (metricProjector H C N r) N N) N N
      hp.wk (wellFormedRect_scaleMat s (symmProj p C H N r) N N) (matEq_symm hProjEq.wk)
      (Prf.hyp0 : Δ1 ⊢[PRAAx] _)
    have hMat := hBase.wk.iffMp hSymInt
    exact matEntryAtLeast_congr_matEq_bound (s := vg) (t := vg) hp.wk (ZT.derive rfl)
      (matEq_symm hAdjEq.wk) hMat
  · let Δ2 : List (Fm PTm n) := matEntryAtLeast p vg (scaleMat s (adjProjectorNum H C N r) N N) N N :: Γ
    have hMat := matEntryAtLeast_congr_matEq_bound (s := vg) (t := vg) hp.wk (ZT.derive rfl)
      hAdjEq.wk (Prf.hyp0 : Δ2 ⊢[PRAAx] _)
    have hSymInt := hBase.wk.iffMpr hMat
    exact integralRect_congr_matEq p
      (scaleMat s (metricProjector H C N r) N N) (scaleMat s (symmProj p C H N r) N N) N N
      hp.wk (wellFormedRect_scaleMat s (metricProjector H C N r) N N) hProjEq.wk hSymInt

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
  have hNz : Γ ⊢[PRAAx] nonzero d := by
    refine .orE (zero_or_succ (zabs (numeratorOf d))) ?_ ?_
    · let Δ0 : List (Fm PTm n) := (zabs (numeratorOf d) ≐ zero) :: Γ
      have hEq0 : Δ0 ⊢[PRAAx] rationalEq d scalarZero :=
        rationalEq_zero_of_zabs_eq_zero (a := d) (Prf.hyp0 : Δ0 ⊢[PRAAx] _)
      have hAt : Δ0 ⊢[PRAAx] atLeast p (ZT.ofNat (succ e)) d :=
        atLeast_of_rationalEq_zero p d (ZT.ofNat (succ e)) hEq0
      exact .botE _ (hNot.wk.impE hAt)
    · exact OrderTactics.one_le_of_ne_zero (.impI (succ_ne_zero' _ (Prf.hyp1.eqSymm.eqTrans Prf.hyp0)))
  have hLe : Γ ⊢[PRAAx] zle (value p d) (ZT.ofNat e) := by
    let lhs : PTm n := (value p d).pos + zero
    let rhs : PTm n := e + (value p d).neg
    refine .orE (le_total lhs rhs) Prf.hyp0 ?_
    let Δ1 : List (Fm PTm n) := le rhs lhs :: Γ
    refine .orE (lt_or_eq_of_le (Prf.hyp0 : Δ1 ⊢[PRAAx] le rhs lhs)) ?_ ?_
    · let Δ : List (Fm PTm n) := lt rhs lhs :: Δ1
      have hLt : Δ ⊢[PRAAx] le (succ rhs) lhs := Prf.hyp0
      have hSuccLe : Δ ⊢[PRAAx] zle (ZT.ofNat (succ e)) (value p d) :=
        le_congr (succ_add e (value p d).neg).eqSymm (.eqRefl lhs) hLt
      have hAt : Δ ⊢[PRAAx] atLeast p (ZT.ofNat (succ e)) d := .impI hSuccLe.wk
      exact .botE _ (hNot.wk.wk.impE hAt)
    · let Δeq : List (Fm PTm n) := (rhs ≐ lhs) :: Δ1
      exact le_congr (Prf.hyp0 : Δeq ⊢[PRAAx] rhs ≐ lhs) (.eqRefl rhs) (le_refl rhs)
  exact .andI hNz hLe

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
  have hMono : Γ ⊢[PRAAx] matEntryAtLeast p (value p (determinant G r))
      (scaleMat (ratio p a zero) (adjProjectorNum H C N r) N N) N N := by
    refine matEntryAtLeast_intro p (value p (determinant G r))
      (scaleMat (ratio p a zero) (adjProjectorNum H C N r) N N) N N ?_
    let p₂ := Syn.shift (Syn.shift p)
    let e₂ := Syn.shift (Syn.shift e)
    let G₂ := Syn.shift (Syn.shift G); let r₂ := Syn.shift (Syn.shift r)
    let B₂ := Syn.shift (Syn.shift (scaleMat (ratio p a zero) (adjProjectorNum H C N r) N N))
    let N₂ := Syn.shift (Syn.shift N)
    let Δ := lt (var 0) N₂ :: lt (var 1) N₂ :: (Γ.map Fm.shift).map Fm.shift
    have hValLe₂ : Δ ⊢[PRAAx] zle (value p₂ (determinant G₂ r₂)) (ZT.ofNat e₂) := by
      have htmp := hDet.andE₂.shift.shift.wk (ψ := lt (var 1) N₂) |>.wk (ψ := lt (var 0) N₂)
      have heq1 : ((zle (value p (determinant G r)) (ZT.ofNat e)).shift).shift =
          zle (value p₂ (determinant G₂ r₂)) (ZT.ofNat e₂) := by
        have hsub : ∀ {k l : ℕ} (σ : Fin k → PTm l) (u v : ZT k),
            (zle u v).subst σ = zle (ZT.subst σ u) (ZT.subst σ v) := by
          intro k l σ u v; simp only [zle, ZT.subst, subst_le, PTm.subst_add]
        rw [Fm.shift, Fm.shift, hsub, hsub, subst_value, subst_value]
        simp only [ZT.ofNat, ZT.subst, ConciseIPRA.PTm.subst_zero, p₂, G₂, r₂, e₂,
          Syn.shift, subst_determinant]
      rwa [heq1] at htmp
    have hEnt₂ : Δ ⊢[PRAAx] matEntryAtLeast p₂ (ZT.ofNat e₂) B₂ N₂ N₂ := by
      have htmp := hEntries.shift.shift.wk (ψ := lt (var 1) N₂) |>.wk (ψ := lt (var 0) N₂)
      have heq2 : ((matEntryAtLeast p (ZT.ofNat e)
          (scaleMat (ratio p a zero) (adjProjectorNum H C N r) N N) N N).shift).shift =
          matEntryAtLeast p₂ (ZT.ofNat e₂) B₂ N₂ N₂ := by
        simp only [Fm.shift, subst_matEntryAtLeast, ZT.ofNat, ZT.subst,
          ConciseIPRA.PTm.subst_zero]; rfl
      rwa [heq2] at htmp
    have hEqV : ztShift (ztShift (value p (determinant G r))) = value p₂ (determinant G₂ r₂) := by
      simp only [ztShift_value, p₂, G₂, r₂, Syn.shift, subst_determinant]
    rw [hEqV]
    exact atLeast_mono hValLe₂ (matEntryAtLeast_elim hEnt₂ Prf.hyp1 Prf.hyp0)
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
  have hEntries : Γ ⊢[PRAAx] matEntryAtLeast p (ZT.ofNat e)
      (scaleMat (ratio p a zero) (adjProjectorNum H C N r) N N) N N := by
    refine matEntryAtLeast_intro p (ZT.ofNat e)
      (scaleMat (ratio p a zero) (adjProjectorNum H C N r) N N) N N ?_
    let p₂ := Syn.shift (Syn.shift p)
    let a₂ := Syn.shift (Syn.shift a); let e₂ := Syn.shift (Syn.shift e)
    let A₂ := Syn.shift (Syn.shift (adjProjectorNum H C N r))
    let N₂ := Syn.shift (Syn.shift N)
    let Δ := lt (var 0) N₂ :: lt (var 1) N₂ :: (Γ.map Fm.shift).map Fm.shift
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, subst_prime, Syn.shift] using hp.shift.shift.wk.wk
    have hea₂ : Δ ⊢[PRAAx] le e₂ a₂ := by
      simpa only [Δ, e₂, a₂, Fm.shift, subst_le, Syn.shift] using hea.shift.shift.wk.wk
    have hAdj₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ N₂ N₂ := by
      simpa only [Δ, p₂, A₂, N₂, Fm.shift, subst_integralRect, Syn.shift]
        using hAdjInt.shift.shift.wk.wk
    have hA0 := atLeast_zero_of_integral hp₂ (integralRect_at hAdj₂ Prf.hyp1 Prf.hyp0)
    have hVr := value_ratio p₂ a₂ zero hp₂
    have hRatAt : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat a₂) (ratio p₂ a₂ zero) :=
      atLeast_congr_bound
        (ZT.derive (by
          rw [ZT.toZ_eq hVr.andE₂]
          simp only [ZT.toZ, ZT.ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero]))
        (.impI (zle_refl _))
    have hMul := atLeast_multiply hp₂ hRatAt hA0
    have hLeBound : Δ ⊢[PRAAx] zle (ZT.ofNat e₂) (ZT.ofNat a₂ + ZT.ofNat zero) := by
      have eL : Δ ⊢[PRAAx] e₂ ≐ (ZT.ofNat e₂).pos + (ZT.ofNat a₂ + ZT.ofNat zero).neg := by
        change Δ ⊢[PRAAx] e₂ ≐ e₂ + (zero + zero)
        apply deriveNat
        simp only [LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_zero, map_add, map_zero]
        ring
      have eR : Δ ⊢[PRAAx] a₂ ≐ (ZT.ofNat a₂ + ZT.ofNat zero).pos + (ZT.ofNat e₂).neg := by
        change Δ ⊢[PRAAx] a₂ ≐ (a₂ + zero) + zero
        apply deriveNat
        simp only [LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_zero, map_add, map_zero]
        ring
      exact le_congr eL eR hea₂
    have hScEq : Syn.shift (Syn.shift (scaleMat (ratio p a zero) (adjProjectorNum H C N r) N N)) =
        scaleMat (ratio p₂ a₂ zero) A₂ N₂ N₂ := by
      simp only [p₂, a₂, A₂, N₂, Syn.shift, subst_scaleMat, subst_ratio,
        ConciseIPRA.PTm.subst_zero]
    have hCell := floor_of_equal p₂
      (cell (scaleMat (ratio p₂ a₂ zero) A₂ N₂ N₂) (var 1) (var 0))
      (multiply (ratio p₂ a₂ zero) (cell A₂ (var 1) (var 0)))
      (ZT.ofNat e₂) hp₂
      (rationalEq_of_eq (scaleMat_at (ratio p₂ a₂ zero) A₂ N₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
      (atLeast_mono hLeBound hMul)
    rw [← hScEq] at hCell
    simpa only [ztShift_ofNat, e₂] using hCell
  have hProjInt := (metricProjector_denom_of_exhibited_precision p H C N r a e hp hExh hEntries).andE₂
  have hIdInt : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p a zero) (identityMat N) N N) N N :=
    integralRect_scaleMat p (ratio p a zero) (identityMat N) N N hp
      (integral_ratio_zero p a hp) (integralRect_identityMat p N hp)
  have hComplEq : Γ ⊢[PRAAx]
      matEq (scaleMat (ratio p a zero) (metricComplementProjector H C N r) N N)
        (matSub (scaleMat (ratio p a zero) (identityMat N) N N)
          (scaleMat (ratio p a zero) (metricProjector H C N r) N N) N N) N N :=
    scaleMat_sub (ratio p a zero) (identityMat N) (metricProjector H C N r) N N
  have hComplInt : Γ ⊢[PRAAx]
      integralRect p (scaleMat (ratio p a zero) (metricComplementProjector H C N r) N N) N N :=
    integralRect_congr_matEq p _ _ N N hp
      (wellFormedRect_scaleMat (ratio p a zero) (metricComplementProjector H C N r) N N)
      hComplEq
      (integralRect_matSub p _ _ N N hp hIdInt hProjInt)
  exact .andI hProjInt hComplInt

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
  have hIff : Γ ⊢[PRAAx] Fm.iff
      (integralRect p (scaleMat (ratio p a zero) (metricProjector H_Q V (v * h) (w * h))
        (v * h) (v * h)) (v * h) (v * h))
      (matEntryAtLeast p thresh B (v * h) (v * h)) := by
    refine .andI (.impI ?_) (.impI ?_)
    · exact matEntryAtLeast_congr_matEq_bound hp.wk hValEq.wk
        (matEq_refl B (v * h) (v * h)) (hBase.wk.iffMp Prf.hyp0)
    · exact hBase.wk.iffMpr
        (matEntryAtLeast_congr_matEq_bound hp.wk (ZT.derive (ZT.toZ_eq hValEq.wk).symm)
          (matEq_refl B (v * h) (v * h)) Prf.hyp0)
  exact .andI (.andI hCongrVal.andE₁ hValEq) hIff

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
  refine .andI (.impI ?_) (.impI ?_)
  · exact matEntryAtLeast_congr_matEq_bound hp.wk hThreshEq.wk
      (matEq_refl B (v * h) (v * h)) (hMain.wk.iffMp Prf.hyp0)
  · exact hMain.wk.iffMpr
      (matEntryAtLeast_congr_matEq_bound hp.wk (ZT.derive (ZT.toZ_eq hThreshEq.wk).symm)
        (matEq_refl B (v * h) (v * h)) Prf.hyp0)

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
  refine matEq_intro _ _ one one ?_
  let S₂ := Syn.shift (Syn.shift S)
  let Δ := lt (var 0) one :: lt (var 1) one :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi0 : Δ ⊢[PRAAx] (var 1 : PTm (n + 2)) ≐ zero :=
    eq_zero_of_le_zero (Order.le_of_lt_succ Prf.hyp1)
  have hj0 : Δ ⊢[PRAAx] (var 0 : PTm (n + 2)) ≐ zero :=
    eq_zero_of_le_zero (Order.le_of_lt_succ Prf.hyp0)
  have hS : Δ ⊢[PRAAx] cell S₂ (var 1) (var 0) ≐ cell S₂ zero zero :=
    cell_congr (.eqRefl S₂) hi0 hj0
  have hId : Δ ⊢[PRAAx] cell (identityMat one) (var 1) (var 0) ≐ scalarOne :=
    (cell_congr (.eqRefl _) hi0 hj0).eqTrans
      ((identityMat_at one zero zero (le_refl one) (le_refl one)).eqTrans (condVal_one (isEq_self zero)))
  have hSc : Δ ⊢[PRAAx]
      cell (scaleMat (cell S₂ zero zero) (identityMat one) one one) (var 1) (var 0) ≐
        recode (cell S₂ zero zero) :=
    (scaleMat_at (cell S₂ zero zero) (identityMat one) one one (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      ((multiply_congr (.eqRefl _) hId).eqTrans (multiply_one_right (cell S₂ zero zero)))
  have hRat : Δ ⊢[PRAAx] rationalEq (cell S₂ (var 1) (var 0))
      (cell (scaleMat (cell S₂ zero zero) (identityMat one) one one) (var 1) (var 0)) :=
    rationalEq_trans (rationalEq_of_eq hS)
      (rationalEq_trans (rationalEq_symm (rationalEq_recode (cell S₂ zero zero)))
        (rationalEq_of_eq hSc.eqSymm))
  simpa only [Δ, S₂, one, Syn.shift, subst_scaleMat, subst_cell, subst_identityMat,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hRat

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
  have hGmat : Γ ⊢[PRAAx] matEq G (scaleMat q (identityMat one) one one) one one :=
    matEq_one_by_one G
  have hRecMul : Γ ⊢[PRAAx]
      matEq (matMul G (scaleMat (reciprocal q) (identityMat one) one one) one one one)
        (identityMat one) one one := by
    have s1 := matMul_congr_left (scaleMat (reciprocal q) (identityMat one) one one) one one one hGmat
    have s2 := scaleMat_mul_right (Γ := Γ) q (identityMat one)
      (scaleMat (reciprocal q) (identityMat one) one one) one one one
    have s3 := scaleMat_congr_matEq (Γ := Γ) (rationalEq_refl q)
      (matMul_id_left (scaleMat (reciprocal q) (identityMat one) one one) one one)
    have s4 := scaleMat_scaleMat (Γ := Γ) q (reciprocal q) (identityMat one) one one
    have s5 := scaleMat_congr_matEq (Γ := Γ) (rationalEq_of_eq (multiply_reciprocal_right q hq))
      (matEq_refl (identityMat one) one one)
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
      (matEq_trans s5 (scaleMat_one (identityMat one) one one)))))
  have hInvEq : Γ ⊢[PRAAx] matEq (ratInv G one)
      (scaleMat (reciprocal q) (identityMat one) one one) one one :=
    matInv_unique G (ratInv G one) (scaleMat (reciprocal q) (identityMat one) one one) one
      (ratInv_mul_left G one hDetNZ) hRecMul
  have hSignedAdjOne : Γ ⊢[PRAAx] matEq (signedAdj G one) (identityMat one) one one :=
    matEq_trans (scaleMat_congr_matEq hDetOne hInvEq)
      (matEq_trans (scaleMat_scaleMat q (reciprocal q) (identityMat one) one one)
        (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (multiply_reciprocal_right q hq))
          (matEq_refl (identityMat one) one one)) (scaleMat_one (identityMat one) one one)))
  have hAdjNum : Γ ⊢[PRAAx] matEq (adjProjectorNum H u N one) (lineRankOneNum H u N) N N := by
    have s1 : Γ ⊢[PRAAx] matEq (matMul u (signedAdj G one) N one one) u N one :=
      matEq_trans (matMul_congr_right u N one one hSignedAdjOne) (matMul_id_right u N one)
    have s2 : Γ ⊢[PRAAx] matEq
        (matMul (matMul (matMul u (signedAdj G one) N one one) (transpose u N one) N one N) H N N N)
        (matMul (matMul u (transpose u N one) N one N) H N N N) N N :=
      matMul_congr_left H N N N (matMul_congr_left (transpose u N one) N one N s1)
    exact matEq_trans s2 (matMul_assoc u (transpose u N one) H N one N N)
  have hProjEq : Γ ⊢[PRAAx] matEq (metricProjector H u N one) (lineProjector H u N) N N := by
    have s1 : Γ ⊢[PRAAx] matEq (matMul u (ratInv G one) N one one)
        (scaleMat (reciprocal q) u N one) N one :=
      matEq_trans (matMul_congr_right u N one one hInvEq)
        (matEq_trans (scaleMat_mul_left (reciprocal q) u (identityMat one) N one one)
          (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right u N one)))
    have s2 : Γ ⊢[PRAAx] matEq
        (matMul (matMul u (ratInv G one) N one one) (transpose u N one) N one N)
        (scaleMat (reciprocal q) (matMul u (transpose u N one) N one N) N N) N N :=
      matEq_trans (matMul_congr_left (transpose u N one) N one N s1)
        (scaleMat_mul_right (reciprocal q) u (transpose u N one) N one N)
    have s3 : Γ ⊢[PRAAx] matEq (metricProjector H u N one)
        (scaleMat (reciprocal q) (matMul (matMul u (transpose u N one) N one N) H N N N) N N) N N :=
      matEq_trans (matMul_congr_left H N N N s2)
        (scaleMat_mul_right (reciprocal q) (matMul u (transpose u N one) N one N) H N N N)
    exact matEq_trans s3
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_assoc u (transpose u N one) H N one N N))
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
  have hLine := metricProjector_one_eq_lineProjector H u N hq
  have hValEq := (congr_value p (determinant (metricGram H u N one) one) (quadForm H u N)
    hp hq hLine.andE₂.andE₁).andE₂
  have hBase := metricProjector_denom_iff_adjProjectorNum p H u N one a hp hLine.andE₁
  have hProjSc : Γ ⊢[PRAAx]
      matEq (scaleMat (ratio p a zero) (lineProjector H u N) N N)
        (scaleMat (ratio p a zero) (metricProjector H u N one) N N) N N :=
    scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm hLine.andE₂.andE₂.andE₂)
  have hNumSc : Γ ⊢[PRAAx]
      matEq (scaleMat (ratio p a zero) (adjProjectorNum H u N one) N N)
        (scaleMat (ratio p a zero) (lineRankOneNum H u N) N N) N N :=
    scaleMat_congr_matEq (rationalEq_refl _) hLine.andE₂.andE₂.andE₁
  refine .andI (.impI ?_) (.impI ?_)
  · have hMInt := integralRect_congr_matEq p
      (scaleMat (ratio p a zero) (metricProjector H u N one) N N)
      (scaleMat (ratio p a zero) (lineProjector H u N) N N) N N hp.wk
      (wellFormedRect_scaleMat (ratio p a zero) (metricProjector H u N one) N N)
      (matEq_symm hProjSc.wk) Prf.hyp0
    exact matEntryAtLeast_congr_matEq_bound hp.wk hValEq.wk hNumSc.wk (hBase.wk.iffMp hMInt)
  · have hAdjEnt := matEntryAtLeast_congr_matEq_bound hp.wk
      (ZT.derive (ZT.toZ_eq hValEq.wk).symm) (matEq_symm hNumSc.wk) Prf.hyp0
    have hMInt := hBase.wk.iffMpr hAdjEnt
    exact integralRect_congr_matEq p
      (scaleMat (ratio p a zero) (lineProjector H u N) N N)
      (scaleMat (ratio p a zero) (metricProjector H u N one) N N) N N hp.wk
      (wellFormedRect_scaleMat (ratio p a zero) (lineProjector H u N) N N)
      hProjSc.wk hMInt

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
    apply deriveNat
    simp only [one, two, LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_add,
      LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero, map_mul, map_add, map_one, map_zero]
    ring
  refine .andI hFact (.impI ?_)
  let Δ := (le ((PTm.monus v r) * (K + one)) v ⋏ le b U) :: Γ
  have h0 : Δ ⊢[PRAAx] le ((PTm.monus v r) * (K + one)) v ⋏ le b U := Prf.hyp0
  have hProdLe : Δ ⊢[PRAAx] le ((PTm.monus v r) * (K + one) * b) (v * U) :=
    le_trans (mul_le_mul_right b h0.andE₁) (mul_le_mul_left v h0.andE₂)
  have hAuxLe : Δ ⊢[PRAAx] le auxCost (v * U) :=
    le_congr hFact.wk.eqSymm (.eqRefl (v * U)) hProdLe
  have hThree : Δ ⊢[PRAAx] le (auxCost + two * v * U) ((succ two) * v * U) := by
    refine le_of_comb (sl hAuxLe) ?_ (nn_sl hAuxLe)
    simp only [sl_def, two, LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul,
      LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero, map_add, map_mul, map_one, map_zero]
    ring
  exact .andI hAuxLe hThree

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
  have hCongr : Γ ⊢[PRAAx]
      Syn.subst ![p, k.pos, k.neg, x] (atLeastFailBit (var 0) ⟨var 1, var 2⟩ (var 3) : PTm 4) ≐
      Syn.subst ![p', k'.pos, k'.neg, x'] (atLeastFailBit (var 0) ⟨var 1, var 2⟩ (var 3) : PTm 4) :=
    Prf.eqCongr (atLeastFailBit (var 0) ⟨var 1, var 2⟩ (var 3) : PTm 4) fun idx => by
      fin_cases idx
      · exact hp
      · exact hkp
      · exact hkn
      · exact hx
  simp only [subst_atLeastFailBit, ZT.subst, Syn.subst_var] at hCongr
  exact hCongr

/-- Exact soundness of `atLeastFailBit`: `atLeastFailBit p k x ≐ zero ↔ atLeast p k x`. -/
theorem atLeastFailBit_eq_zero_iff (p : PTm n) (k : ZT n) (x : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (atLeastFailBit p k x ≐ zero) (atLeast p k x) := by
  let a : PTm n := zabs (numeratorOf x)
  let m : PTm n := PTm.monus (k.pos + (value p x).neg) ((value p x).pos + k.neg)
  refine .andI (.impI ?_) (.impI ?_)
  · refine .impI ?_
    let Δ : List (Fm PTm n) := nonzero x :: (atLeastFailBit p k x ≐ zero) :: Γ
    have hNz : Δ ⊢[PRAAx] le one a := Prf.hyp0
    have hBit0 : Δ ⊢[PRAAx] nzBit a * nzBit m ≐ zero := Prf.hyp1
    have ha1 : Δ ⊢[PRAAx] nzBit a ≐ one := by
      refine .orE (zero_or_succ a) ?_ ?_
      · let Δ0 : List (Fm PTm n) := (a ≐ zero) :: Δ
        have h1le0 : Δ0 ⊢[PRAAx] le one zero :=
          le_congr (.eqRefl one) (Prf.hyp0 : Δ0 ⊢[PRAAx] a ≐ zero) hNz.wk
        exact succ_ne_zero' _ ((monus_zero one).eqSymm.eqTrans h1le0)
      · let Δs : List (Fm PTm n) := (a ≐ succ (PTm.pred a)) :: Δ
        exact (congrMonus (.eqRefl one) (congrMonus (.eqRefl one)
          (Prf.hyp0 : Δs ⊢[PRAAx] a ≐ succ (PTm.pred a)))).eqTrans (nzBit_succ' (PTm.pred a))
    have hmBit0 : Δ ⊢[PRAAx] nzBit m ≐ zero :=
      (one_mul (nzBit m)).eqSymm.eqTrans
        ((congrMul ha1.eqSymm (.eqRefl (nzBit m))).eqTrans hBit0)
    refine .orE (zero_or_succ m) Prf.hyp0 ?_
    let Δms : List (Fm PTm n) := (m ≐ succ (PTm.pred m)) :: Δ
    have h10 : Δms ⊢[PRAAx] one ≐ zero :=
      (nzBit_succ' (PTm.pred m)).eqSymm.eqTrans
        ((congrMonus (.eqRefl one) (congrMonus (.eqRefl one)
          (Prf.hyp0 : Δms ⊢[PRAAx] m ≐ succ (PTm.pred m)).eqSymm)).eqTrans hmBit0.wk)
    exact succ_ne_zero' _ h10
  · let Δ : List (Fm PTm n) := atLeast p k x :: Γ
    have hAt : Δ ⊢[PRAAx] nonzero x ⟶ zle k (value p x) := Prf.hyp0
    refine .orE (zero_or_succ a) ?_ ?_
    · let Δ0 : List (Fm PTm n) := (a ≐ zero) :: Δ
      have ha0 : Δ0 ⊢[PRAAx] nzBit a ≐ zero :=
        (congrMonus (.eqRefl one) (congrMonus (.eqRefl one) (Prf.hyp0 : Δ0 ⊢[PRAAx] a ≐ zero))).eqTrans
          nzBit_zero'
      exact (congrMul ha0 (.eqRefl (nzBit m))).eqTrans (zero_mul (nzBit m))
    · let Δs : List (Fm PTm n) := (a ≐ succ (PTm.pred a)) :: Δ
      have hNz : Δs ⊢[PRAAx] nonzero x :=
        OrderTactics.one_le_of_ne_zero (.impI (succ_ne_zero' _ (Prf.hyp1.eqSymm.eqTrans Prf.hyp0)))
      have hm0 : Δs ⊢[PRAAx] m ≐ zero := hAt.wk.impE hNz
      have hmBit0 : Δs ⊢[PRAAx] nzBit m ≐ zero :=
        (congrMonus (.eqRefl one) (congrMonus (.eqRefl one) hm0)).eqTrans nzBit_zero'
      exact (congrMul (.eqRefl (nzBit a)) hmBit0).eqTrans (mul_zero (nzBit a))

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

private theorem congr_pair {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pairT a b ≐ pairT a' b' := by
  simpa only [inst2, subst_pairT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    congrInst2 (pairT (var 0) (var 1)) ha hb

private theorem inst2_rowAtLeastFailBody (p : PTm n) (k : ZT n) (B Q i j : PTm n) :
    Γ ⊢[PRAAx] inst2 rowAtLeastFailBody j (pairT i (packAtLeastParam p k B Q)) ≐
      atLeastFailBit p k (cell B i j) := by
  let par := packAtLeastParam p k B Q
  let arg := pairT i par
  have e : inst2 rowAtLeastFailBody j arg =
      atLeastFailBit (fstT (sndT arg))
        ⟨fstT (sndT (sndT arg)), fstT (sndT (sndT (sndT arg)))⟩
        (cell (fstT (sndT (sndT (sndT (sndT arg))))) (fstT arg) j) := by
    change Syn.subst ![j, arg] rowAtLeastFailBody = _
    simp only [rowAtLeastFailBody, subst_atLeastFailBit, ZT.subst, subst_cell, subst_fstT,
      subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e]
  have ePar : Γ ⊢[PRAAx] sndT arg ≐ par := snd_pair i par
  have ep : Γ ⊢[PRAAx] fstT (sndT arg) ≐ p := (congr_fst ePar).eqTrans (fst_pair p _)
  have es1 : Γ ⊢[PRAAx] sndT (sndT arg) ≐ pairT k.pos (pairT k.neg (pairT B Q)) :=
    (congr_snd ePar).eqTrans (snd_pair p _)
  have ekp : Γ ⊢[PRAAx] fstT (sndT (sndT arg)) ≐ k.pos :=
    (congr_fst es1).eqTrans (fst_pair k.pos _)
  have es2 : Γ ⊢[PRAAx] sndT (sndT (sndT arg)) ≐ pairT k.neg (pairT B Q) :=
    (congr_snd es1).eqTrans (snd_pair k.pos _)
  have ekn : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT arg))) ≐ k.neg :=
    (congr_fst es2).eqTrans (fst_pair k.neg _)
  have es3 : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT arg))) ≐ pairT B Q :=
    (congr_snd es2).eqTrans (snd_pair k.neg _)
  have eB : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT arg)))) ≐ B :=
    (congr_fst es3).eqTrans (fst_pair B Q)
  have ei : Γ ⊢[PRAAx] fstT arg ≐ i := fst_pair i par
  have ec : Γ ⊢[PRAAx] cell (fstT (sndT (sndT (sndT (sndT arg))))) (fstT arg) j ≐ cell B i j :=
    cell_congr eB ei (.eqRefl j)
  exact congr_atLeastFailBit ep ekp ekn ec

private theorem inst2_matAtLeastFailRowBody (p : PTm n) (k : ZT n) (B Q i : PTm n) :
    Γ ⊢[PRAAx] inst2 matAtLeastFailRowBody i (packAtLeastParam p k B Q) ≐
      ap2 (sumF rowAtLeastFailBody) Q (pairT i (packAtLeastParam p k B Q)) := by
  let par := packAtLeastParam p k B Q
  have e : inst2 matAtLeastFailRowBody i par =
      ap2 (sumF rowAtLeastFailBody) (sndT (sndT (sndT (sndT par)))) (pairT i par) := by
    change Syn.subst ![i, par] matAtLeastFailRowBody = _
    simp only [matAtLeastFailRowBody, subst_ap2, subst_pairT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e]
  have es1 : Γ ⊢[PRAAx] sndT par ≐ pairT k.pos (pairT k.neg (pairT B Q)) := snd_pair p _
  have es2 : Γ ⊢[PRAAx] sndT (sndT par) ≐ pairT k.neg (pairT B Q) :=
    (congr_snd es1).eqTrans (snd_pair k.pos _)
  have es3 : Γ ⊢[PRAAx] sndT (sndT (sndT par)) ≐ pairT B Q :=
    (congr_snd es2).eqTrans (snd_pair k.neg _)
  have eQ : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT par))) ≐ Q :=
    (congr_snd es3).eqTrans (snd_pair B Q)
  simpa only [inst2, subst_ap2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    congrInst2 (ap2 (sumF rowAtLeastFailBody) (var 0) (var 1)) eQ (.eqRefl (pairT i par))

/-- **Exact 2D Matrix Valuation-Bound Reflection (`sections/rh_reference.tex` lines 68–73)**:
`matrixAtLeastFailCount p k B P Q ≐ zero` **if and only if** `matEntryAtLeast p k B P Q`. -/
theorem matrixAtLeastFailCount_eq_zero_iff (p : PTm n) (k : ZT n) (B P Q : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (matrixAtLeastFailCount p k B P Q ≐ zero) (matEntryAtLeast p k B P Q) := by
  refine .andI (.impI ?_) (.impI ?_)
  · refine matEntryAtLeast_intro p k B P Q ?_
    let p₂ := Syn.shift (Syn.shift p)
    let k₂ := ztShift (ztShift k)
    let B₂ := Syn.shift (Syn.shift B)
    let P₂ := Syn.shift (Syn.shift P); let Q₂ := Syn.shift (Syn.shift Q)
    let Δ := lt (var 0) Q₂ :: lt (var 1) P₂ ::
      ((((matrixAtLeastFailCount p k B P Q ≐ zero) :: Γ).map Fm.shift).map Fm.shift)
    have hSum0 : Δ ⊢[PRAAx] matrixAtLeastFailCount p₂ k₂ B₂ P₂ Q₂ ≐ zero := by
      have htmp := (Prf.hyp0 : ((matrixAtLeastFailCount p k B P Q ≐ zero) :: Γ) ⊢[PRAAx] _).shift.shift.wk
        (ψ := lt (var 1) P₂) |>.wk (ψ := lt (var 0) Q₂)
      have heq0 : (((matrixAtLeastFailCount p k B P Q ≐ zero).shift).shift) =
          (matrixAtLeastFailCount p₂ k₂ B₂ P₂ Q₂ ≐ zero) := by
        simp only [Fm.shift, Fm.subst_eq, subst_matrixAtLeastFailCount,
          ConciseIPRA.PTm.subst_zero]; rfl
      simpa only [Δ, List.map_cons] using (heq0 ▸ htmp)
    have hRow0 := (inst2_matAtLeastFailRowBody (Γ := Δ) p₂ k₂ B₂ Q₂ (var 1)).eqSymm.eqTrans
      (sum_zero_elim matAtLeastFailRowBody hSum0 Prf.hyp1)
    have hCell0 := (inst2_rowAtLeastFailBody (Γ := Δ) p₂ k₂ B₂ Q₂ (var 1) (var 0)).eqSymm.eqTrans
      (sum_zero_elim rowAtLeastFailBody hRow0 Prf.hyp0)
    exact (atLeastFailBit_eq_zero_iff (Γ := Δ) p₂ k₂ (cell B₂ (var 1) (var 0))).iffMp hCell0
  · let Δ := matEntryAtLeast p k B P Q :: Γ
    have hAllRows : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P) ⟶
        inst2 matAtLeastFailRowBody (var 0) (Syn.shift (packAtLeastParam p k B Q)) ≐ zero) := by
      refine .allI (.impI ?_)
      let i : PTm (n + 1) := var 0
      let p₁ := Syn.shift p; let k₁ := ztShift k
      let B₁ := Syn.shift B; let P₁ := Syn.shift P; let Q₁ := Syn.shift Q
      let Δ₁ := lt i P₁ :: Δ.map Fm.shift
      have hPar₁ : Syn.shift (packAtLeastParam p k B Q) = packAtLeastParam p₁ k₁ B₁ Q₁ := by
        simp only [packAtLeastParam, p₁, k₁, ztShift, B₁, Q₁, Syn.shift, subst_pairT]
      rw [hPar₁]
      refine (inst2_matAtLeastFailRowBody (Γ := Δ₁) p₁ k₁ B₁ Q₁ i).eqTrans ?_
      refine sum_zero_of_bounded rowAtLeastFailBody (pairT i (packAtLeastParam p₁ k₁ B₁ Q₁)) Q₁ ?_
      refine .allI (.impI ?_)
      let j : PTm (n + 1 + 1) := var 0
      let i₂ := Syn.shift i
      let p₂ := Syn.shift p₁; let k₂ := ztShift k₁
      let B₂ := Syn.shift B₁; let P₂ := Syn.shift P₁; let Q₂ := Syn.shift Q₁
      let Δ₂ := lt j Q₂ :: Δ₁.map Fm.shift
      have hPar₂ : Syn.shift (pairT i (packAtLeastParam p₁ k₁ B₁ Q₁)) =
          pairT i₂ (packAtLeastParam p₂ k₂ B₂ Q₂) := by
        simp only [packAtLeastParam, i₂, p₂, k₂, ztShift, B₂, Q₂, Syn.shift, subst_pairT]
      rw [hPar₂]
      have hi₂ : Δ₂ ⊢[PRAAx] lt i₂ P₂ := by
        simpa only [Δ₂, i₂, P₂, Fm.shift, subst_lt, Syn.shift] using
          (Prf.hyp0 : Δ₁ ⊢[PRAAx] lt i P₁).shift.wk
      have hMat₂ : Δ₂ ⊢[PRAAx] matEntryAtLeast p₂ k₂ B₂ P₂ Q₂ := by
        have htmp := (Prf.hyp0 : Δ ⊢[PRAAx] matEntryAtLeast p k B P Q).shift.wk
          (ψ := lt i P₁) |>.shift.wk (ψ := lt j Q₂)
        have heqM : (((matEntryAtLeast p k B P Q).shift).shift) =
            matEntryAtLeast p₂ k₂ B₂ P₂ Q₂ := by
          simp only [Fm.shift, subst_matEntryAtLeast]; rfl
        exact heqM ▸ htmp
      have hAtCell := matEntryAtLeast_elim hMat₂ hi₂ Prf.hyp0
      exact (inst2_rowAtLeastFailBody (Γ := Δ₂) p₂ k₂ B₂ Q₂ i₂ j).eqTrans
        ((atLeastFailBit_eq_zero_iff (Γ := Δ₂) p₂ k₂ (cell B₂ i₂ j)).iffMpr hAtCell)
    exact sum_zero_of_bounded matAtLeastFailRowBody (packAtLeastParam p k B Q) P hAllRows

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
  let B := scaleMat (ratio p a zero) (adjProjectorNum H C N r) N N
  have h1 := metricProjector_denom_iff_adjProjectorNum p H C N r a hp hdetG
  have h2 := matrixAtLeastFailCount_eq_zero_iff (Γ := Γ) p (value p (determinant G r)) B N N
  exact .andI
    (.impI (h2.wk.iffMpr (h1.wk.iffMp Prf.hyp0)))
    (.impI (h1.wk.iffMpr (h2.wk.iffMp Prf.hyp0)))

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
  let B := scaleMat (ratio p a zero) (lineRankOneNum H u N) N N
  have h1 := lineProjector_denom_iff_quadForm p H u N a hp hq
  have h2 := matrixAtLeastFailCount_eq_zero_iff (Γ := Γ) p (value p (quadForm H u N)) B N N
  exact .andI
    (.impI (h2.wk.iffMpr (h1.wk.iffMp Prf.hyp0)))
    (.impI (h1.wk.iffMpr (h2.wk.iffMp Prf.hyp0)))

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
  let G := metricGram H C N r
  have nonpos_eq_zero : ∀ {x y : PTm n}, (Γ ⊢[PRAAx] x + y ≐ zero) →
      (Γ ⊢[PRAAx] x ≐ zero) ∧ (Γ ⊢[PRAAx] y ≐ zero) := by
    intro x y hxy
    have hxLe : Γ ⊢[PRAAx] le x zero :=
      le_congr (.eqRefl x) hxy (le_add_right x y)
    have hyLe : Γ ⊢[PRAAx] le y zero :=
      le_congr (.eqRefl y) hxy (le_add_left y x)
    exact ⟨eq_zero_of_le_zero hxLe, eq_zero_of_le_zero hyLe⟩
  have sA := nonpos_eq_zero hZero
  have s12 := nonpos_eq_zero sA.1
  have s345 := nonpos_eq_zero sA.2
  have s45 := nonpos_eq_zero s345.2
  have hAtAux := ((atLeastFailBit_eq_zero_iff p (ZT.ofNat zero) N_aux).iffMp s12.1).impE hAuxNZ
  have hRecNZ := RationalDivision.reciprocal_nonzero N_aux hAuxNZ
  have hAtRec := ((atLeastFailBit_eq_zero_iff p (ZT.ofNat zero) (reciprocal N_aux)).iffMp s12.2).impE hRecNZ
  have hValRec := RationalPrimeValuationOrder.value_reciprocal p N_aux hp hAuxNZ
  have hValLe0 : Γ ⊢[PRAAx] zle (value p N_aux) (ZT.ofNat zero) := by
    have hNegGe0 : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (- value p N_aux) :=
      zle_congr (ZT.derive rfl) hValRec.andE₂ hAtRec
    exact le_congr (add_comm zero (value p N_aux).pos) (add_comm (value p N_aux).neg zero) hNegGe0
  have hAuxVal0 : Γ ⊢[PRAAx] ZT.eq (value p N_aux) (ZT.ofNat zero) :=
    RationalPrimeValuationOrder.zle_antisymm hValLe0 hAtAux
  have hRatio := (atLeastFailBit_eq_zero_iff p ⟨zero, e_tw⟩ R_tw).iffMp s345.1
  have hSubProj := (metricProjector_denom_iff_failCount_zero p H C N r a_sub hp hdetG).iffMpr s45.1
  have hLineProj := (lineProjector_denom_iff_failCount_zero p H u N a_line hp hq).iffMpr s45.2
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
