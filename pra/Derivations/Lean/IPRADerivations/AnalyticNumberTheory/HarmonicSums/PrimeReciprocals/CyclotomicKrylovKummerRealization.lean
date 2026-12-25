import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBaseField
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclotomicKummerRadicalOrder

/-! # Rectangular Krylov realization of Kummer radical orders over cyclotomic bases

Eliminates all seven matrix-level embedding, retraction, and intertwining
hypotheses (`J₀`, `L₀`, `left₀`, `hbase`, matrix `hroot`, matrix `hSig₀`, and
matrix `hSigω`) from `CyclotomicKummerRadicalOrder.lean`, reducing Kummer
field law, `orderData`, `CyclicInclusion`, automatic degree-`N` Hilbert 90,
`EulerProjection`, and sample-free residue-tag orbit locking for
`radicalOrder N L A` over `cyclotomicOrder L` to `r × 1` field-element
equations in `(Ω, aΩ, r)`:

- `Φ_L(ζ) = 0`: `lt one (phi L) ⟶ (regRep Ω r ζ)^(phi L) · aΩ ≈ J₀ · lastPower L`
- `ω^N = J₀(α)`: `(regRep Ω r ω)^N · aΩ ≈ J₀ · (op L A · stdCol (phi L) zero)`
- `σ ∈ End_alg(Ω)`: `respects Ω Sig r` and `Sig · aΩ ≈ aΩ`
- `σ(ζ) = ζ`: `Sig · ζ ≈ ζ`
- `σ(ω) = ω · J₀(u₀)`: `Sig · ω ≈ algMul Ω r ω (J₀ · u₀)`

where `J₀ := rectKrylov (regRep Ω r ζ) aΩ r (phi L)` and
`L₀ := RationalInnerInverse.inverse J₀ r (phi L)` are constructed automatically.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
  (base_power cyclotomic_algebra lastPower op)
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant
  (isRatField isRatField_zero_or_nonzero_regRep)
open LeanProofs.IPRA.Analysis.RationalArgmin (subst_rationalEq)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matMul_zero_left matMul_zero_right subst_zeroMat zeroMat zeroMat_at)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_of_eq rationalEq_trans)
open LeanProofs.IPRA.Analysis.RationalColumnList (column pack subst_pack)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (commute_power freePowers integralCycle power power_intertwine subst_power power_zero power_succ)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct (respects respects_matrix scalar_identity_nonzero twistedWitness)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection)
open LeanProofs.IPRA.Analysis.RationalInnerInverse (inverse left_inverse_of_injective)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_at subst_matEq matEq_of_action matEq_of_eq matEq_refl matEq_symm matEq_trans
   matMul subst_matMul matMul_assoc matMul_congr_left matMul_congr_right
   matMul_id_left matMul_id_right sameAction subst_sameAction)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat scaleMat_one)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (generator_step powerBasis)
open LeanProofs.IPRA.Analysis.RationalOrthogonalBasis (vecZero)
open LeanProofs.IPRA.Analysis.RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open LeanProofs.IPRA.Analysis.RationalRegularTransport (entry_power transportAt subst_transportAt)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algCoords_regRep algMul inRegAlg inRegAlg_ratInv inRegAlg_regRep isCommRatAlg subst_isCommRatAlg isRatAlg_leftUnit
   matMul_stdCol regRep subst_regRep regRep_algMul regRep_comm regRep_congr_matEq
   regRep_stdCol regRep_zero stdCol subst_stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Automatic intertwining and computed left inverse for field homs
-- ============================================================================

section AutomaticFieldHomomorphismRetraction

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def baseIntertwinesW99 (J₀ F Ω r h : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
      (matMul (regRep (Syn.shift Ω) (Syn.shift r)
        (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
        (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
      (Syn.shift r) (Syn.shift h))

ipra_subst baseIntertwinesW99 [Syn.subst_shift, Syn.shift_subst, subst_matEq, subst_matMul,
  subst_entry, subst_regRep, subst_stdCol, InductTactics.subst_one]

private theorem baseIntertwinesW99_at {J₀ F Ω r h j : PTm n}
    (hbi : Γ ⊢[PRAAx] baseIntertwinesW99 J₀ F Ω r h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul J₀ (entry F j) r h h)
      (matMul (regRep Ω r (matMul J₀ (stdCol h j) r h one)) J₀ r r h) r h := by
  have hall := hbi.allE j
  simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_entry,
    subst_regRep, subst_stdCol, Syn.subst_inst_shift, Syn.subst_var, InductTactics.subst_one] at hall
  exact hall.impE hj

private theorem base_transport_of_hbase_w99 {F Ω J₀ h r : PTm n}
    (hbase : Γ ⊢[PRAAx] baseIntertwinesW99 J₀ F Ω r h) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      transportAt (Syn.shift F) (Syn.shift Ω) (Syn.shift J₀) (Syn.shift J₀)
        (Syn.shift h) (Syn.shift r) (stdCol (Syn.shift h) (var 0))) := by
  refine .allI (.impI ?_)
  have hbs : List.map Fm.shift Γ ⊢[PRAAx]
      baseIntertwinesW99 (Syn.shift J₀) (Syn.shift F) (Syn.shift Ω) (Syn.shift r) (Syn.shift h) := by
    have t := hbase.shift; unfold Fm.shift at t; rw [subst_baseIntertwinesW99] at t; exact t
  have hi : (lt (var 0) (Syn.shift h) :: List.map Fm.shift Γ) ⊢[PRAAx]
      lt (var 0) (Syn.shift h) := Prf.hyp0
  have hrep := regRep_stdCol (Syn.shift F) (Syn.shift h) (var 0) hi
  unfold transportAt
  exact matEq_trans
    (matMul_congr_right (Syn.shift J₀) (Syn.shift r) (Syn.shift h) (Syn.shift h) hrep)
    (baseIntertwinesW99_at hbs.wk hi)

/-- Any algebra map intertwining basis matrices intertwines `regRep F h Z` for every `Z`. -/
theorem hom_intertwines_regRep {F Ω aΩ J₀ h r : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (Z : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul J₀ (regRep F h Z) r h h)
      (matMul (regRep Ω r (matMul J₀ Z r h one)) J₀ r r h) r h :=
  transportAt_of_basis commF commΩ (base_transport_of_hbase_w99 hbase) Z

/-- Every unital algebra homomorphism between rational fields is injective. -/
theorem fieldHom_injective {F Ω aΩ J₀ h r : PTm n}
    (fldF : Γ ⊢[PRAAx] isRatField F (stdCol h zero) h)
    (fldΩ : Γ ⊢[PRAAx] isRatField Ω aΩ r)
    (hr : Γ ⊢[PRAAx] le one r)
    (hunit : Γ ⊢[PRAAx] matEq (matMul J₀ (stdCol h zero) r h one) aΩ r one)
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (X : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul J₀ X r h one) (zeroMat r one) r one ⟶ vecZero X h := by
  refine .impI ?_
  have hx : (matEq (matMul J₀ X r h one) (zeroMat r one) r one :: Γ) ⊢[PRAAx]
      matEq (matMul J₀ X r h one) (zeroMat r one) r one := Prf.hyp0
  ipra_rcases isRatField_zero_or_nonzero_regRep fldF.wk X as hz | hnz with
    [fldF, fldΩ, hr, hunit, hbase, hx]
  · have hX0 : _ ⊢[PRAAx] matEq X (zeroMat h one) h one :=
      ipra_chain matEq_trans [
        matEq_symm (algCoords_regRep F (stdCol h zero) h X fldF.andE₁.andE₁),
        matMul_congr_left (stdCol h zero) h h one hz,
        matMul_zero_left h h one (stdCol h zero)]
    unfold vecZero
    ipra_enter [hi] with [hX0] using
      [subst_matEq, subst_zeroMat, GaussianPolynomialDeterminantTerms.subst_cell,
       subst_rationalEq, RationalGaussianEmbedding.subst_scalarZero,
       InductTactics.subst_one, PTm.subst_zero]
    ipra_scope i sh Δ
    exact rationalEq_trans
      (matEq_at hX0 hi (le_refl one))
      (rationalEq_of_eq (zeroMat_at (sh h) one i zero hi (le_refl one)))
  · let invX := ratInv (regRep F h X) h
    let Y := matMul invX (stdCol h zero) h h one
    have hregY := inRegAlg_ratInv fldF.andE₁.andE₁ (inRegAlg_regRep F (stdCol h zero) h X fldF.andE₁.andE₁) hnz
    have hYX : _ ⊢[PRAAx] matEq (matMul (regRep F h Y) X h h one) (stdCol h zero) h one :=
      ipra_chain matEq_trans [
        matMul_congr_left X h h one (matEq_symm hregY),
        matMul_congr_right invX h h one (matEq_symm (algCoords_regRep F (stdCol h zero) h X fldF.andE₁.andE₁)),
        matEq_symm (matMul_assoc invX (regRep F h X) (stdCol h zero) h h h one),
        matMul_congr_left (stdCol h zero) h h one (ratInv_mul_left (regRep F h X) h hnz),
        matMul_id_left (stdCol h zero) h one]
    have ha0 : _ ⊢[PRAAx] matEq aΩ (zeroMat r one) r one :=
      ipra_chain matEq_trans [
        matEq_symm hunit,
        matMul_congr_right J₀ r h one (matEq_symm hYX),
        matEq_symm (matMul_assoc J₀ (regRep F h Y) X r h h one),
        matMul_congr_left X r h one (hom_intertwines_regRep fldF.andE₁ fldΩ.andE₁ hbase Y),
        matMul_assoc (regRep Ω r (matMul J₀ Y r h one)) J₀ X r r h one,
        matMul_congr_right (regRep Ω r (matMul J₀ Y r h one)) r r one hx,
        matMul_zero_right r r one (regRep Ω r (matMul J₀ Y r h one))]
    have hid0 : _ ⊢[PRAAx] matEq (scaleMat (natCode one) (identityMat r) r r) (zeroMat r r) r r :=
      ipra_chain matEq_trans [
        scaleMat_one (identityMat r) r r,
        matEq_symm (isRatAlg_leftUnit fldΩ.andE₁.andE₁),
        regRep_congr_matEq ha0,
        regRep_zero Ω r]
    exact .botE _ ((scalar_identity_nonzero hr (le_refl one)).impE hid0)

/-- Automatic computed left inverse `L₀ := inverse J₀ r h` for any unital algebra
homomorphism between rational fields. -/
theorem fieldHom_computed_retraction {F Ω aΩ J₀ h r : PTm n}
    (fldF : Γ ⊢[PRAAx] isRatField F (stdCol h zero) h)
    (fldΩ : Γ ⊢[PRAAx] isRatField Ω aΩ r)
    (hr : Γ ⊢[PRAAx] le one r)
    (hunit : Γ ⊢[PRAAx] matEq (matMul J₀ (stdCol h zero) r h one) aΩ r one)
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h))) :
    Γ ⊢[PRAAx] matEq (matMul (inverse J₀ r h) J₀ h r h) (identityMat h) h h :=
  left_inverse_of_injective (fun X => fieldHom_injective fldF fldΩ hr hunit hbase X)

end AutomaticFieldHomomorphismRetraction

-- ============================================================================
-- Section 2: Rectangular Krylov matrix and vector reductions
-- ============================================================================

section RectangularKrylovSubfieldAndVectorReductions

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rectKrylovBody : PTm 2 :=
  let r := sndT (var 1)
  matMul (power (fstT (fstT (var 1))) r (var 0)) (sndT (fstT (var 1))) r r one

/-- Rectangular `r × h` Krylov matrix `[X, T X, ..., T^{h-1} X]` over `ℚ`. -/
def rectKrylov (T X r h : PTm n) : PTm n :=
  pack rectKrylovBody r h (pairT (pairT T X) r)

ipra_subst rectKrylov [subst_pack]

private theorem rectKrylovBody_at (T X r i : PTm n) :
    Γ ⊢[PRAAx] inst2 rectKrylovBody i (pairT (pairT T X) r) ≐
      matMul (power T r i) X r r one := by
  ipra_eval [rectKrylovBody, subst_matMul, subst_power]

theorem rectKrylov_at (T X : PTm n) {r h i : PTm n} (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (matMul (rectKrylov T X r h) (stdCol h i) r h one)
      (matMul (power T r i) X r r one) r one :=
  matEq_trans (matMul_stdCol (rectKrylov T X r h) r h i hi)
    (matEq_trans (column rectKrylovBody r (pairT (pairT T X) r) hi)
      (matEq_of_eq (rectKrylovBody_at T X r i)))

theorem rectKrylov_zero (T X : PTm n) {r h : PTm n} (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] matEq (matMul (rectKrylov T X r h) (stdCol h zero) r h one) X r one := by
  refine matEq_trans (rectKrylov_at T X (i := zero) hh) ?_
  ipra_rw [power_zero T r] using [subst_matEq, subst_matMul]
  exact matMul_id_left X r one

theorem rectKrylov_succ (T X : PTm n) {r h i : PTm n} (hi : Γ ⊢[PRAAx] lt (succ i) h) :
    Γ ⊢[PRAAx] matEq (matMul (rectKrylov T X r h) (stdCol h (succ i)) r h one)
      (matMul T (matMul (rectKrylov T X r h) (stdCol h i) r h one) r r one) r one := by
  refine matEq_trans (rectKrylov_at T X hi) ?_
  ipra_rw [power_succ T r i] using [subst_matEq, subst_matMul]
  exact matEq_trans (matMul_assoc T (power T r i) X r r r one)
    (matMul_congr_right T r r one (matEq_symm (rectKrylov_at T X (i := i) (le_of_lt hi))))

attribute [irreducible] rectKrylovBody rectKrylov

/-- In a commutative rational algebra `(Ω, aΩ, r)`, `regRep Ω r ((regRep Ω r ζ)^i · aΩ) ≈ (regRep Ω r ζ)^i`. -/
theorem regRep_power_unit {Ω aΩ r ζ : PTm n} (i : PTm n)
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r) :
    let T := regRep Ω r ζ
    Γ ⊢[PRAAx] matEq (regRep Ω r (matMul (power T r i) aΩ r r one)) (power T r i) r r := by
  dsimp only
  ipra_binduct i using [subst_matEq, subst_regRep, subst_matMul, subst_power, InductTactics.subst_one]
  · exact ipra_chain matEq_trans [
      regRep_congr_matEq (matEq_trans
        (matMul_congr_left aΩ r r one (matEq_of_eq (power_zero (regRep Ω r ζ) r)))
        (matMul_id_left aΩ r one)),
      isRatAlg_leftUnit commΩ.andE₁,
      matEq_symm (matEq_of_eq (power_zero (regRep Ω r ζ) r))]
  · ipra_step [ih] with [commΩ] using
      [subst_matEq, subst_regRep, subst_matMul, subst_power, InductTactics.subst_one]
    ipra_scope j sh Δ
    let T' := regRep (sh Ω) (sh r) (sh ζ)
    have hpow : Δ ⊢[PRAAx] matEq (power T' (sh r) (succ j))
        (matMul T' (power T' (sh r) j) (sh r) (sh r) (sh r)) (sh r) (sh r) :=
      matEq_of_eq (power_succ T' (sh r) j)
    exact ipra_chain matEq_trans [
      regRep_congr_matEq (matEq_trans
        (matMul_congr_left (sh aΩ) (sh r) (sh r) one hpow)
        (matMul_assoc T' (power T' (sh r) j) (sh aΩ) (sh r) (sh r) (sh r) one)),
      regRep_algMul (sh Ω) (sh aΩ) (sh r) (sh ζ) (matMul (power T' (sh r) j) (sh aΩ) (sh r) (sh r) one) commΩ.andE₁,
      matMul_congr_right T' (sh r) (sh r) (sh r) ih,
      matEq_symm hpow]

private theorem rectKrylov_column_step {E T X r h i : PTm n}
    (basis : Γ ⊢[PRAAx] powerBasis E h)
    (last : Γ ⊢[PRAAx] matEq (matMul (power T r h) X r r one)
      (matMul (rectKrylov T X r h) (matMul (entry E one) (stdCol h (pred h)) h h one) r h one) r one)
    (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (matMul T (matMul (rectKrylov T X r h) (stdCol h i) r h one) r r one)
      (matMul (rectKrylov T X r h) (matMul (entry E one) (stdCol h i) h h one) r h one) r one := by
  ipra_rcases lt_or_le (succ i) h as low | endAt with [basis, last, hi]
  · exact matEq_trans (matEq_symm (rectKrylov_succ T X low))
      (matMul_congr_right (rectKrylov T X r h) r h one (matEq_symm (generator_step basis low)))
  · have full := le_antisymm hi endAt
    have pos := (congrPred full.eqSymm).eqTrans (pred_succ i)
    have next : _ ⊢[PRAAx] power T r h ≐ matMul T (power T r i) r r r :=
      (congrAp2 _ full.eqSymm (.eqRefl _)).eqTrans (power_succ T r i)
    ipra_rw [pos, next] at last using [subst_matEq, subst_matMul, subst_stdCol]
    exact matEq_trans (matMul_congr_right T r r one (rectKrylov_at T X hi))
      (matEq_trans (matEq_symm (matMul_assoc T (power T r i) X r r r one)) last)

/-- Rectangular intertwining `T · rectKrylov T X r h ≈ rectKrylov T X r h · entry E one`
from a single last-column relation. -/
theorem rectKrylov_intertwine {E T X r h : PTm n}
    (basis : Γ ⊢[PRAAx] powerBasis E h)
    (last : Γ ⊢[PRAAx] matEq (matMul (power T r h) X r r one)
      (matMul (rectKrylov T X r h) (matMul (entry E one) (stdCol h (pred h)) h h one) r h one) r one) :
    Γ ⊢[PRAAx] matEq (matMul T (rectKrylov T X r h) r r h)
      (matMul (rectKrylov T X r h) (entry E one) r h h) r h := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hi] with [basis, last] using
    [subst_matEq, subst_matMul, subst_stdCol, subst_entry, subst_power, PTm.subst_pred, InductTactics.subst_one]
  ipra_scope i sh Δ
  exact matEq_trans
    (matMul_assoc (sh T) (rectKrylov (sh T) (sh X) (sh r) (sh h)) (stdCol (sh h) i) (sh r) (sh r) (sh h) one)
    (matEq_trans (rectKrylov_column_step basis last hi)
      (matEq_symm (matMul_assoc (rectKrylov (sh T) (sh X) (sh r) (sh h)) (entry (sh E) one) (stdCol (sh h) i)
        (sh r) (sh h) (sh h) one)))

/-- Automatically produces the full `hbase` intertwining formula for `rectKrylov (regRep Ω r ζ) aΩ r (phi L)`
over the computed cyclotomic table `multiplication one L zero (phi L)` from the single
cyclotomic polynomial relation `hφ` (`Φ_L(ζ) = 0`). -/
private theorem subst_phi {m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    Syn.subst σ (phi a) = phi (Syn.subst σ a) := by
  simp [phi, subst_ap2]

theorem rectKrylov_cyclotomic_hbase {L Ω aΩ r ζ : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (hφ : Γ ⊢[PRAAx] lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r ζ) r (phi L)) aΩ r r one)
        (matMul (rectKrylov (regRep Ω r ζ) aΩ r (phi L)) (lastPower L) r (phi L) one) r one) :
    let F := CyclotomicPowerColumn.multiplication one L zero (phi L)
    let J₀ := rectKrylov (regRep Ω r ζ) aΩ r (phi L)
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0)) (Syn.shift r) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift (phi L)))
        (Syn.shift r) (Syn.shift (phi L))) := by
  dsimp only
  ipra_enter [hi] with [hL, commΩ, hφ] using
    [subst_matEq, subst_matMul, subst_regRep, subst_entry, subst_stdCol, subst_power,
     subst_rectKrylov, subst_isCommRatAlg, CyclotomicPowerColumn.subst_multiplication,
     CyclotomicPowerColumn.subst_lastPower, subst_phi,
     InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
  ipra_scope i sh Δ
  let F' := CyclotomicPowerColumn.multiplication one (sh L) zero (phi (sh L))
  let h' := phi (sh L)
  let T' := regRep (sh Ω) (sh r) (sh ζ)
  let J' := rectKrylov T' (sh aΩ) (sh r) h'
  have hh' := phi_positive (Γ := Δ) hL
  have algF := (cyclotomic_algebra (Γ := Δ) hL).andE₁
  ipra_rcases lt_or_le one h' as hgt | hle1 with [hL, commΩ, hφ, hi, hh', algF]
  · have hint := rectKrylov_intertwine (base_power hL) (hφ.impE hgt)
    have hpowF : _ ⊢[PRAAx] matEq (entry F' i) (power (entry F' one) h' i) h' h' :=
      entry_power algF (base_power hL) hgt hi
    have hcomm := power_intertwine i hint
    have hreg := regRep_power_unit (Ω := sh Ω) (aΩ := sh aΩ) (r := sh r) (ζ := sh ζ) i commΩ
    have hcol := rectKrylov_at T' (sh aΩ) (r := sh r) hi
    exact ipra_chain matEq_trans [
      matMul_congr_right J' (sh r) h' h' hpowF,
      matEq_symm hcomm,
      matMul_congr_left J' (sh r) (sh r) h' (matEq_symm hreg),
      matMul_congr_left J' (sh r) (sh r) h' (regRep_congr_matEq (matEq_symm hcol))]
  · have h1 : _ ⊢[PRAAx] h' ≐ one := le_antisymm hle1 hh'
    have hi0 : _ ⊢[PRAAx] i ≐ zero := Order.eq_zero_of_lt_one (lt_congr (.eqRefl i) h1 hi)
    have hEi := matEq_of_eq (M := h') (N := h') (by
      show _ ⊢[PRAAx] entry F' i ≐ entry F' zero
      ipra_rw [hi0] using [subst_entry])
    have hci := matEq_of_eq (M := h') (N := one) (by
      show _ ⊢[PRAAx] stdCol h' i ≐ stdCol h' zero
      ipra_rw [hi0] using [subst_stdCol])
    have hE0 : _ ⊢[PRAAx] matEq (entry F' zero) (identityMat h') h' h' :=
      matEq_trans (matEq_symm (regRep_stdCol F' h' zero hh')) (isRatAlg_leftUnit algF)
    have hJ0 : _ ⊢[PRAAx] matEq (matMul J' (stdCol h' zero) (sh r) h' one) (sh aΩ) (sh r) one :=
      rectKrylov_zero T' (sh aΩ) hh'
    exact ipra_chain matEq_trans [
      matMul_congr_right J' (sh r) h' h' hEi,
      matMul_congr_right J' (sh r) h' h' hE0,
      matMul_id_right J' (sh r) h',
      matEq_symm (matMul_id_left J' (sh r) h'),
      matMul_congr_left J' (sh r) (sh r) h' (matEq_symm (isRatAlg_leftUnit commΩ.andE₁)),
      matMul_congr_left J' (sh r) (sh r) h' (regRep_congr_matEq (matEq_symm hJ0)),
      matMul_congr_left J' (sh r) (sh r) h' (regRep_congr_matEq
        (matMul_congr_right J' (sh r) h' one (matEq_symm hci)))]

/-- Reduces the `r × h` root matrix equation `ω^N · J₀ ≈ J₀ · B` to the `r × 1`
vector equation `ω^N · aΩ ≈ J₀ · (B · e₀)`. -/
theorem hbase_root_of_unit_col {F Ω aΩ J₀ B ω N h r : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (_hh : Γ ⊢[PRAAx] le one h)
    (hunit : Γ ⊢[PRAAx] matEq (matMul J₀ (stdCol h zero) r h one) aΩ r one)
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hω : Γ ⊢[PRAAx] matEq (matMul (power (regRep Ω r ω) r N) aΩ r r one)
      (matMul J₀ (matMul B (stdCol h zero) h h one) r h one) r one) :
    Γ ⊢[PRAAx] matEq (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h := by
  have hbi : Γ ⊢[PRAAx] baseIntertwinesW99 J₀ F Ω r h := hbase
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hc] with [commF, commΩ, hunit, hbi, hB, hω] using
    [subst_matEq, subst_matMul, subst_regRep, subst_power, subst_stdCol, subst_baseIntertwinesW99,
     InductTactics.subst_one]
  ipra_scope c sh Δ
  let b₀ := matMul (sh B) (stdCol (sh h) zero) (sh h) (sh h) one
  let jc := matMul (sh J₀) (stdCol (sh h) c) (sh r) (sh h) one
  let W := regRep (sh Ω) (sh r) (sh ω)
  have hcol_id : Δ ⊢[PRAAx] matEq (stdCol (sh h) c)
      (matMul (regRep (sh F) (sh h) (stdCol (sh h) c)) (stdCol (sh h) zero) (sh h) (sh h) one)
      (sh h) one :=
    matEq_symm (algCoords_regRep (sh F) (stdCol (sh h) zero) (sh h) (stdCol (sh h) c) commF.andE₁)
  have hjc : Δ ⊢[PRAAx] matEq jc (matMul (regRep (sh Ω) (sh r) jc) (sh aΩ) (sh r) (sh r) one)
      (sh r) one :=
    ipra_chain matEq_trans [
      matMul_congr_right (sh J₀) (sh r) (sh h) one hcol_id,
      matEq_symm (matMul_assoc (sh J₀) (regRep (sh F) (sh h) (stdCol (sh h) c)) (stdCol (sh h) zero)
        (sh r) (sh h) (sh h) one),
      matMul_congr_left (stdCol (sh h) zero) (sh r) (sh h) one
        (hom_intertwines_regRep commF commΩ hbi (stdCol (sh h) c)),
      matMul_assoc (regRep (sh Ω) (sh r) jc) (sh J₀) (stdCol (sh h) zero) (sh r) (sh r) (sh h) one,
      matMul_congr_right (regRep (sh Ω) (sh r) jc) (sh r) (sh r) one hunit]
  have hregW := regRep_power_unit (Ω := sh Ω) (aΩ := sh aΩ) (r := sh r) (ζ := sh ω) (sh N) commΩ
  have hcommW := matEq_symm (commute_power (sh N) (regRep_comm (sh Ω) (sh aΩ) (sh r) jc (sh ω) commΩ))
  have hLHS : Δ ⊢[PRAAx] matEq
      (matMul (matMul (power W (sh r) (sh N)) (sh J₀) (sh r) (sh r) (sh h)) (stdCol (sh h) c)
        (sh r) (sh h) one)
      (matMul (regRep (sh Ω) (sh r) jc) (matMul (power W (sh r) (sh N)) (sh aΩ) (sh r) (sh r) one)
        (sh r) (sh r) one) (sh r) one :=
    ipra_chain matEq_trans [
      matMul_assoc (power W (sh r) (sh N)) (sh J₀) (stdCol (sh h) c) (sh r) (sh r) (sh h) one,
      matMul_congr_right (power W (sh r) (sh N)) (sh r) (sh r) one hjc,
      matEq_symm (matMul_assoc (power W (sh r) (sh N)) (regRep (sh Ω) (sh r) jc) (sh aΩ)
        (sh r) (sh r) (sh r) one),
      matMul_congr_left (sh aΩ) (sh r) (sh r) one hcommW,
      matMul_assoc (regRep (sh Ω) (sh r) jc) (power W (sh r) (sh N)) (sh aΩ)
        (sh r) (sh r) (sh r) one]
  have hRHS : Δ ⊢[PRAAx] matEq
      (matMul (matMul (sh J₀) (sh B) (sh r) (sh h) (sh h)) (stdCol (sh h) c) (sh r) (sh h) one)
      (matMul (regRep (sh Ω) (sh r) jc) (matMul (power W (sh r) (sh N)) (sh aΩ) (sh r) (sh r) one)
        (sh r) (sh r) one) (sh r) one :=
    ipra_chain matEq_trans [
      matMul_congr_left (stdCol (sh h) c) (sh r) (sh h) one (matMul_congr_right (sh J₀) (sh r) (sh h) (sh h) hB),
      matMul_congr_left (stdCol (sh h) c) (sh r) (sh h) one (hom_intertwines_regRep commF commΩ hbi b₀),
      matMul_assoc (regRep (sh Ω) (sh r) (matMul (sh J₀) b₀ (sh r) (sh h) one)) (sh J₀) (stdCol (sh h) c)
        (sh r) (sh r) (sh h) one,
      matMul_congr_left jc (sh r) (sh r) one (regRep_congr_matEq (matEq_symm hω)),
      matMul_congr_left jc (sh r) (sh r) one hregW,
      matMul_congr_right (power W (sh r) (sh N)) (sh r) (sh r) one hjc,
      matEq_symm (matMul_assoc (power W (sh r) (sh N)) (regRep (sh Ω) (sh r) jc) (sh aΩ)
        (sh r) (sh r) (sh r) one),
      matMul_congr_left (sh aΩ) (sh r) (sh r) one hcommW,
      matMul_assoc (regRep (sh Ω) (sh r) jc) (power W (sh r) (sh N)) (sh aΩ)
        (sh r) (sh r) (sh r) one]
  exact matEq_trans hLHS (matEq_symm hRHS)

/-- Any algebra endomorphism `respects Ω Sig r` intertwines `regRep Ω r Z` for every `Z`. -/
theorem respects_intertwines_regRep {Ω aΩ Sig r : PTm n}
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (hresp : Γ ⊢[PRAAx] respects Ω Sig r) (Z : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul Sig (regRep Ω r Z) r r r)
      (matMul (regRep Ω r (matMul Sig Z r r one)) Sig r r r) r r :=
  matEq_symm (respects_matrix commΩ hresp Z)

/-- If an algebra endomorphism `Sig` fixes both `aΩ` and `ζ`, it fixes the entire
rectangular Krylov matrix `rectKrylov (regRep Ω r ζ) aΩ r h`. -/
theorem rectKrylov_fixed_of_gen {Ω aΩ Sig ζ h r : PTm n}
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (hresp : Γ ⊢[PRAAx] respects Ω Sig r)
    (hSig_unit : Γ ⊢[PRAAx] matEq (matMul Sig aΩ r r one) aΩ r one)
    (hSig_ζ : Γ ⊢[PRAAx] matEq (matMul Sig ζ r r one) ζ r one) :
    let J₀ := rectKrylov (regRep Ω r ζ) aΩ r h
    Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h := by
  dsimp only
  have hint : Γ ⊢[PRAAx] matEq (matMul Sig (regRep Ω r ζ) r r r)
      (matMul (regRep Ω r ζ) Sig r r r) r r :=
    matEq_trans (respects_intertwines_regRep commΩ hresp ζ)
      (matMul_congr_left Sig r r r (regRep_congr_matEq hSig_ζ))
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hi] with [hint, hSig_unit] using
    [subst_matEq, subst_matMul, subst_regRep, subst_stdCol, subst_power,
     subst_rectKrylov, InductTactics.subst_one]
  ipra_scope i sh Δ
  have hcol := rectKrylov_at (regRep (sh Ω) (sh r) (sh ζ)) (sh aΩ) (r := sh r) hi
  have hpow := matEq_symm (power_intertwine i (matEq_symm hint))
  exact ipra_chain matEq_trans [
    matMul_assoc (sh Sig) (rectKrylov (regRep (sh Ω) (sh r) (sh ζ)) (sh aΩ) (sh r) (sh h))
      (stdCol (sh h) i) (sh r) (sh r) (sh h) one,
    matMul_congr_right (sh Sig) (sh r) (sh r) one hcol,
    matEq_symm (matMul_assoc (sh Sig) (power (regRep (sh Ω) (sh r) (sh ζ)) (sh r) i) (sh aΩ)
      (sh r) (sh r) (sh r) one),
    matMul_congr_left (sh aΩ) (sh r) (sh r) one hpow,
    matMul_assoc (power (regRep (sh Ω) (sh r) (sh ζ)) (sh r) i) (sh Sig) (sh aΩ)
      (sh r) (sh r) (sh r) one,
    matMul_congr_right (power (regRep (sh Ω) (sh r) (sh ζ)) (sh r) i) (sh r) (sh r) one hSig_unit,
    matEq_symm hcol]

/-- Reduces the `r × r` twist matrix equation `Sig · regRep Ω r ω ≈ (regRep Ω r ω · regRep Ω r v) · Sig`
to the `r × 1` vector equation `Sig · ω ≈ algMul Ω r ω v`. -/
theorem respects_twist_of_col {Ω aΩ Sig ω v r : PTm n}
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (hresp : Γ ⊢[PRAAx] respects Ω Sig r)
    (hSig_ω : Γ ⊢[PRAAx] matEq (matMul Sig ω r r one) (algMul Ω r ω v) r one) :
    Γ ⊢[PRAAx] matEq (matMul Sig (regRep Ω r ω) r r r)
      (matMul (matMul (regRep Ω r ω) (regRep Ω r v) r r r) Sig r r r) r r :=
  ipra_chain matEq_trans [
    respects_intertwines_regRep commΩ hresp ω,
    matMul_congr_left Sig r r r (regRep_congr_matEq hSig_ω),
    matMul_congr_left Sig r r r (regRep_algMul Ω aΩ r ω v commΩ.andE₁)]

end RectangularKrylovSubfieldAndVectorReductions

-- ============================================================================
-- Section 3: Embedding-free Kummer theorems for radicalOrder N L A
-- ============================================================================

section ScalarKummerCyclotomicRadicalPackaging

/-- Field law for `radicalOrder N L A` purely from `r × 1` field-element equations
in `(Ω, aΩ, r)` (no `J₀`, `L₀`, `left₀`, `hbase`, matrix `hroot`, `hSig₀`, or `hSigω`). -/
theorem radicalOrder_isRatField_of_krylov_kummer
    {Γ₁ : List (Fm PTm 1)} {N L A Ω aΩ r ζ ω Sig u₀ : PTm 1}
    (fldF : Γ₁ ⊢[PRAAx] isRatField (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L))
    (hN : Γ₁ ⊢[PRAAx] le one N) (hL : Γ₁ ⊢[PRAAx] le one L) (hr : Γ₁ ⊢[PRAAx] le one r)
    (fldΩ : Γ₁ ⊢[PRAAx] isRatField Ω aΩ r)
    (hA_det : Γ₁ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant (op L A) (phi L)))
    (hfree : Γ₁ ⊢[PRAAx] freePowers (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N)
    (hφ : Γ₁ ⊢[PRAAx] lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r ζ) r (phi L)) aΩ r r one)
        (matMul (rectKrylov (regRep Ω r ζ) aΩ r (phi L)) (lastPower L) r (phi L) one) r one)
    (hω : Γ₁ ⊢[PRAAx] matEq (matMul (power (regRep Ω r ω) r N) aΩ r r one)
      (matMul (rectKrylov (regRep Ω r ζ) aΩ r (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r (phi L) one) r one)
    (hresp : Γ₁ ⊢[PRAAx] respects Ω Sig r)
    (hSig_unit : Γ₁ ⊢[PRAAx] matEq (matMul Sig aΩ r r one) aΩ r one)
    (hSig_ζ : Γ₁ ⊢[PRAAx] matEq (matMul Sig ζ r r one) ζ r one)
    (hSig_ω : Γ₁ ⊢[PRAAx] matEq (matMul Sig ω r r one)
      (algMul Ω r ω (matMul (rectKrylov (regRep Ω r ζ) aΩ r (phi L)) u₀ r (phi L) one)) r one) :
    Γ₁ ⊢[PRAAx] isRatField (radicalOrder N L A).E (radicalOrder N L A).e (N * phi L) := by
  let J₀ := rectKrylov (regRep Ω r ζ) aΩ r (phi L)
  have hh := phi_positive hL
  have hunit : Γ₁ ⊢[PRAAx] matEq (matMul J₀ (stdCol (phi L) zero) r (phi L) one) aΩ r one :=
    rectKrylov_zero (regRep Ω r ζ) aΩ hh
  have hbase := rectKrylov_cyclotomic_hbase hL fldΩ.andE₁ hφ
  have hB := op_inRegAlg_cyclotomic A hL
  have hroot := hbase_root_of_unit_col fldF.andE₁ fldΩ.andE₁ hh hunit hbase hB hω
  have left₀ := fieldHom_computed_retraction fldF fldΩ hr hunit hbase
  have hSig₀ := rectKrylov_fixed_of_gen (h := phi L) fldΩ.andE₁ hresp hSig_unit hSig_ζ
  have hSigω := respects_twist_of_col fldΩ.andE₁ hresp hSig_ω
  exact radicalOrder_isRatField_of_base_kummer_twist hN hL fldΩ hA_det hbase hroot hfree
    left₀ hSig₀ hSigω

/-- Full `orderData` for `radicalOrder N L A` purely from `r × 1` field-element equations
in `(Ω, aΩ, r)` and `ord_q` (discharging `J₀`, `L₀`, `left₀`, `hbase`, matrix `hroot`,
`hSig₀`, `hSigω`, `wf`, and `integerRect (op L A)` automatically). -/
theorem radicalOrder_orderData_of_krylov_kummer
    {Γ₁ : List (Fm PTm 1)} {N L A Ω aΩ r ζ ω Sig u₀ : PTm 1}
    (fldF : Γ₁ ⊢[PRAAx] isRatField (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L))
    (hN : Γ₁ ⊢[PRAAx] le one N) (hL : Γ₁ ⊢[PRAAx] le one L) (hr : Γ₁ ⊢[PRAAx] le one r)
    (hA_int : Γ₁ ⊢[PRAAx] integerRows A (phi L) zero)
    (fldΩ : Γ₁ ⊢[PRAAx] isRatField Ω aΩ r)
    (hA_det : Γ₁ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant (op L A) (phi L)))
    (hfree : Γ₁ ⊢[PRAAx] freePowers (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N)
    (hφ : Γ₁ ⊢[PRAAx] lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r ζ) r (phi L)) aΩ r r one)
        (matMul (rectKrylov (regRep Ω r ζ) aΩ r (phi L)) (lastPower L) r (phi L) one) r one)
    (hω : Γ₁ ⊢[PRAAx] matEq (matMul (power (regRep Ω r ω) r N) aΩ r r one)
      (matMul (rectKrylov (regRep Ω r ζ) aΩ r (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r (phi L) one) r one)
    (hresp : Γ₁ ⊢[PRAAx] respects Ω Sig r)
    (hSig_unit : Γ₁ ⊢[PRAAx] matEq (matMul Sig aΩ r r one) aΩ r one)
    (hSig_ζ : Γ₁ ⊢[PRAAx] matEq (matMul Sig ζ r r one) ζ r one)
    (hSig_ω : Γ₁ ⊢[PRAAx] matEq (matMul Sig ω r r one)
      (algMul Ω r ω (matMul (rectKrylov (regRep Ω r ζ) aΩ r (phi L)) u₀ r (phi L) one)) r one) :
    Γ₁ ⊢[PRAAx] orderData (radicalOrder N L A).E (radicalOrder N L A).e (N * phi L)
      (radicalOrder N L A).D := by
  let J₀ := rectKrylov (regRep Ω r ζ) aΩ r (phi L)
  have hh := phi_positive hL
  have hunit : Γ₁ ⊢[PRAAx] matEq (matMul J₀ (stdCol (phi L) zero) r (phi L) one) aΩ r one :=
    rectKrylov_zero (regRep Ω r ζ) aΩ hh
  have hbase := rectKrylov_cyclotomic_hbase hL fldΩ.andE₁ hφ
  have hB := op_inRegAlg_cyclotomic A hL
  have hroot := hbase_root_of_unit_col fldF.andE₁ fldΩ.andE₁ hh hunit hbase hB hω
  have left₀ := fieldHom_computed_retraction fldF fldΩ hr hunit hbase
  have hSig₀ := rectKrylov_fixed_of_gen (h := phi L) fldΩ.andE₁ hresp hSig_unit hSig_ζ
  have hSigω := respects_twist_of_col fldΩ.andE₁ hresp hSig_ω
  exact radicalOrder_orderData_of_base_kummer_twist hN hL hA_int fldΩ hA_det
    hbase hroot hfree left₀ hSig₀ hSigω

/-- Model-level `CyclicInclusion` for `radicalOrder N L A` over `cyclotomicOrder L`
from `r × 1` field-element Kummer equations in `(Ω, aΩ, r)`. -/
theorem radicalOrder_krylov_kummer_cyclicInclusion
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig u₀ : PTm 1}
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hN : le one N ∈ theory M x) (hL : le one L ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : RationalPrimeValuation.nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω : matEq (matMul Sig ω r_a r_a one)
      (algMul Ω r_a ω (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) u₀ r_a (phi L) one))
      r_a one ∈ theory M x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) u₀
    CyclicInclusion M x p q (blockPowerAction U N (phi L)) (projection N (phi L))
      (inclusion N (phi L)) N := by
  let J₀ := rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)
  have hbase : Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r_a) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r_a) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift (phi L)))
        (Syn.shift r_a) (Syn.shift (phi L))) ∈ theory M x :=
    ipra_fact [hL, fldΩ, hφ] => rectKrylov_cyclotomic_hbase hL fldΩ.andE₁ hφ
  have hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a (phi L))
      (matMul J₀ (op L A) r_a (phi L) (phi L)) r_a (phi L) ∈ theory M x :=
    ipra_fact [ord_q, fldΩ, hL, hbase, hω] =>
      hbase_root_of_unit_col ord_q.andE₁.andE₁ fldΩ.andE₁ (phi_positive hL)
        (rectKrylov_zero (regRep Ω r_a ζ) aΩ (phi_positive hL)) hbase
        (op_inRegAlg_cyclotomic A hL) hω
  have left₀ : matEq (matMul (inverse J₀ r_a (phi L)) J₀ (phi L) r_a (phi L))
      (identityMat (phi L)) (phi L) (phi L) ∈ theory M x :=
    ipra_fact [ord_q, fldΩ, hr_a, hL, hbase] =>
      fieldHom_computed_retraction ord_q.andE₁ fldΩ hr_a
        (rectKrylov_zero (regRep Ω r_a ζ) aΩ (phi_positive hL)) hbase
  have hSig₀ : matEq (matMul Sig J₀ r_a r_a (phi L)) J₀ r_a (phi L) ∈ theory M x :=
    ipra_fact [fldΩ, hresp, hSig_unit, hSig_ζ] =>
      rectKrylov_fixed_of_gen fldΩ.andE₁ hresp hSig_unit hSig_ζ
  have hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a (phi L) one)) r_a r_a r_a)
        Sig r_a r_a r_a) r_a r_a ∈ theory M x :=
    ipra_fact [fldΩ, hresp, hSig_ω] =>
      respects_twist_of_col fldΩ.andE₁ hresp hSig_ω
  exact radicalOrder_kummer_cyclicInclusion ord_q fldΩ hN hL hA_int hA_det hcyc
    hbase hroot left₀ hSig₀ hSigω

/-- Automatic integral degree-`N` (`N ≥ 2`) Hilbert 90 on `(radicalOrder N L A).enlarged`
from `r × 1` field-element Kummer equations in `(Ω, aΩ, r)`. -/
theorem radicalOrder_krylov_kummer_hilbert90
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig u₀ W r : PTm 1}
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x) (hL : le one L ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : RationalPrimeValuation.nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω : matEq (matMul Sig ω r_a r_a one)
      (algMul Ω r_a ω (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) u₀ r_a (phi L) one))
      r_a one ∈ theory M x)
    (iw : integerRect W (N * phi L) one ∈ theory M x) (hr : le one r ∈ theory M x)
    (hn : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let U := regRep q.E (phi L) u₀
      matEq (inst2 (cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L)))
        (projection N (phi L)) N) W (var 0))
        (scaleMat (natCode (pw r N)) q.enlarged.e q.d one) q.d one ∈ theory M x) :
    let p := radicalOrder N L A
    let V := transportMatrix p p (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L))
    let γ := twistedWitness p.enlarged.E V p.d W r N
    (integerRect γ p.d one ⋏ neg (vecZero γ p.d) ⋏
      matEq (algMul p.enlarged.E p.d W (matMul V γ p.d p.d one))
        (scaleMat (natCode r) γ p.d one) p.d one) ∈ theory M x := by
  let J₀ := rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)
  have hbase : Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r_a) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r_a) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift (phi L)))
        (Syn.shift r_a) (Syn.shift (phi L))) ∈ theory M x :=
    ipra_fact [hL, fldΩ, hφ] => rectKrylov_cyclotomic_hbase hL fldΩ.andE₁ hφ
  have hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a (phi L))
      (matMul J₀ (op L A) r_a (phi L) (phi L)) r_a (phi L) ∈ theory M x :=
    ipra_fact [ord_q, fldΩ, hL, hbase, hω] =>
      hbase_root_of_unit_col ord_q.andE₁.andE₁ fldΩ.andE₁ (phi_positive hL)
        (rectKrylov_zero (regRep Ω r_a ζ) aΩ (phi_positive hL)) hbase
        (op_inRegAlg_cyclotomic A hL) hω
  have left₀ : matEq (matMul (inverse J₀ r_a (phi L)) J₀ (phi L) r_a (phi L))
      (identityMat (phi L)) (phi L) (phi L) ∈ theory M x :=
    ipra_fact [ord_q, fldΩ, hr_a, hL, hbase] =>
      fieldHom_computed_retraction ord_q.andE₁ fldΩ hr_a
        (rectKrylov_zero (regRep Ω r_a ζ) aΩ (phi_positive hL)) hbase
  have hSig₀ : matEq (matMul Sig J₀ r_a r_a (phi L)) J₀ r_a (phi L) ∈ theory M x :=
    ipra_fact [fldΩ, hresp, hSig_unit, hSig_ζ] =>
      rectKrylov_fixed_of_gen fldΩ.andE₁ hresp hSig_unit hSig_ζ
  have hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a (phi L) one)) r_a r_a r_a)
        Sig r_a r_a r_a) r_a r_a ∈ theory M x :=
    ipra_fact [fldΩ, hresp, hSig_ω] =>
      respects_twist_of_col fldΩ.andE₁ hresp hSig_ω
  exact radicalOrder_kummer_hilbert90 ord_q fldΩ hN2 hL hA_int hA_det hcyc
    hbase hroot left₀ hSig₀ hSigω iw hr hn

/-- End-to-end `EulerProjection` for `radicalOrder N L A` over `cyclotomicOrder L`
from `r × 1` field-element Kummer equations in `(Ω, aΩ, r)`. -/
theorem radicalOrder_krylov_kummer_eulerProjection
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig u₀ k_q r B₀ : PTm 1} {F₀ : PTm 2}
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hN : le one N ∈ theory M x) (hL : le one L ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : RationalPrimeValuation.nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω : matEq (matMul Sig ω r_a r_a one)
      (algMul Ω r_a ω (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) u₀ r_a (phi L) one))
      r_a one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (t : NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      let p := radicalOrder N L A
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    q.EulerProjection p M x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) B₀ N := by
  let J₀ := rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)
  have hbase : Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r_a) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r_a) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift (phi L)))
        (Syn.shift r_a) (Syn.shift (phi L))) ∈ theory M x :=
    ipra_fact [hL, fldΩ, hφ] => rectKrylov_cyclotomic_hbase hL fldΩ.andE₁ hφ
  have hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a (phi L))
      (matMul J₀ (op L A) r_a (phi L) (phi L)) r_a (phi L) ∈ theory M x :=
    ipra_fact [ord_q, fldΩ, hL, hbase, hω] =>
      hbase_root_of_unit_col ord_q.andE₁.andE₁ fldΩ.andE₁ (phi_positive hL)
        (rectKrylov_zero (regRep Ω r_a ζ) aΩ (phi_positive hL)) hbase
        (op_inRegAlg_cyclotomic A hL) hω
  have left₀ : matEq (matMul (inverse J₀ r_a (phi L)) J₀ (phi L) r_a (phi L))
      (identityMat (phi L)) (phi L) (phi L) ∈ theory M x :=
    ipra_fact [ord_q, fldΩ, hr_a, hL, hbase] =>
      fieldHom_computed_retraction ord_q.andE₁ fldΩ hr_a
        (rectKrylov_zero (regRep Ω r_a ζ) aΩ (phi_positive hL)) hbase
  have hSig₀ : matEq (matMul Sig J₀ r_a r_a (phi L)) J₀ r_a (phi L) ∈ theory M x :=
    ipra_fact [fldΩ, hresp, hSig_unit, hSig_ζ] =>
      rectKrylov_fixed_of_gen fldΩ.andE₁ hresp hSig_unit hSig_ζ
  have hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a (phi L) one)) r_a r_a r_a)
        Sig r_a r_a r_a) r_a r_a ∈ theory M x :=
    ipra_fact [fldΩ, hresp, hSig_ω] =>
      respects_twist_of_col fldΩ.andE₁ hresp hSig_ω
  exact radicalOrder_kummer_eulerProjection ord_q fldΩ hN hL hA_int hA_det hcyc
    hbase hroot left₀ hSig₀ hSigω pres_q t hr htag_one

/-- Sample-free, matrix-embedding-free residue-tag orbit locking for `radicalOrder N L A`
over `cyclotomicOrder L` when `kummerLagrangeInv` is integral. -/
theorem radicalOrder_krylov_kummer_unimodular_orbit_locks_residueTag
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig u₀ k_q r B₀ a b : PTm 1} {F₀ : PTm 2}
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x) (hL3 : le (succ two) L ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : RationalPrimeValuation.nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω : matEq (matMul Sig ω r_a r_a one)
      (algMul Ω r_a ω (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) u₀ r_a (phi L) one))
      r_a one ∈ theory M x)
    (iinv : integerRect (kummerLagrangeInv (op L A)
      (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L) (N * phi L)) (N * phi L) one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (t : NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T_p m_p : PTm 1},
      let p := radicalOrder N L A
      PrimeKernel M x p.enlarged.E p.enlarged.d m_p T_p →
      prime m_p ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T_p m_p ≐ m_p) ∈ theory M x →
      le (two + B₀) m_p ∈ theory M x →
      (gcd r m_p ≐ one) ∈ theory M x ∧ (inst2 F₀ m_p (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (ha : (cyclotomicOrder L).enlarged.Active M x a)
    (hb : (cyclotomicOrder L).enlarged.Active M x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  let J₀ := rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hbase : Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r_a) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r_a) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift (phi L)))
        (Syn.shift r_a) (Syn.shift (phi L))) ∈ theory M x :=
    ipra_fact [hL, fldΩ, hφ] => rectKrylov_cyclotomic_hbase hL fldΩ.andE₁ hφ
  have hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a (phi L))
      (matMul J₀ (op L A) r_a (phi L) (phi L)) r_a (phi L) ∈ theory M x :=
    ipra_fact [ord_q, fldΩ, hL, hbase, hω] =>
      hbase_root_of_unit_col ord_q.andE₁.andE₁ fldΩ.andE₁ (phi_positive hL)
        (rectKrylov_zero (regRep Ω r_a ζ) aΩ (phi_positive hL)) hbase
        (op_inRegAlg_cyclotomic A hL) hω
  have left₀ : matEq (matMul (inverse J₀ r_a (phi L)) J₀ (phi L) r_a (phi L))
      (identityMat (phi L)) (phi L) (phi L) ∈ theory M x :=
    ipra_fact [ord_q, fldΩ, hr_a, hL, hbase] =>
      fieldHom_computed_retraction ord_q.andE₁ fldΩ hr_a
        (rectKrylov_zero (regRep Ω r_a ζ) aΩ (phi_positive hL)) hbase
  have hSig₀ : matEq (matMul Sig J₀ r_a r_a (phi L)) J₀ r_a (phi L) ∈ theory M x :=
    ipra_fact [fldΩ, hresp, hSig_unit, hSig_ζ] =>
      rectKrylov_fixed_of_gen fldΩ.andE₁ hresp hSig_unit hSig_ζ
  have hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a (phi L) one)) r_a r_a r_a)
        Sig r_a r_a r_a) r_a r_a ∈ theory M x :=
    ipra_fact [fldΩ, hresp, hSig_ω] =>
      respects_twist_of_col fldΩ.andE₁ hresp hSig_ω
  exact radicalOrder_kummer_unimodular_orbit_locks_residueTag ord_q fldΩ hN2 hL3 hA_int hA_det hcyc
    hbase hroot left₀ hSig₀ hSigω iinv pres_q t hr htag_one ha hb

/-- Sample-free, matrix-embedding-free residue-tag orbit locking for `radicalOrder N L A`
over `cyclotomicOrder L` from the denominator-cleared Kummer witness paired with one
coprime auxiliary Lagrange pair `(α₂, δ₂, q₂)`. -/
theorem radicalOrder_krylov_kummer_coprime_orbit_locks_residueTag
    {M : PRAModel} {x : M.V}
    {N L A Ω aΩ r_a ζ ω Sig u₀ α₂ δ₂ q₂ k_q r B₀ a b : PTm 1} {F₀ : PTm 2}
    (ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hN2 : le two N ∈ theory M x) (hL3 : le (succ two) L ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : RationalPrimeValuation.nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hcyc : integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) u₀) (phi L) N ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω : matEq (matMul Sig ω r_a r_a one)
      (algMul Ω r_a ω (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) u₀ r_a (phi L) one))
      r_a one ∈ theory M x)
    (hq₂ : le one q₂ ∈ theory M x)
    (hcop : (gcd (kummerLagrangeScale (op L A)
      (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L) (N * phi L)) q₂ ≐ one) ∈ theory M x)
    (iα₂ : integerRect α₂ (N * phi L) one ∈ theory M x)
    (iδ₂ : integerRect δ₂ (N * phi L) one ∈ theory M x)
    (hval₂ : let p := radicalOrder N L A
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e
          (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) u₀) N (phi L)) p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (t : NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T_p m_p : PTm 1},
      let p := radicalOrder N L A
      PrimeKernel M x p.enlarged.E p.enlarged.d m_p T_p →
      prime m_p ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T_p m_p ≐ m_p) ∈ theory M x →
      le (two + B₀) m_p ∈ theory M x →
      (gcd r m_p ≐ one) ∈ theory M x ∧ (inst2 F₀ m_p (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (ha : (cyclotomicOrder L).enlarged.Active M x a)
    (hb : (cyclotomicOrder L).enlarged.Active M x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  let J₀ := rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hbase : Fm.all (lt (var 0) (Syn.shift (phi L)) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift (cyclotomicOrder L).E) (var 0))
          (Syn.shift r_a) (Syn.shift (phi L)) (Syn.shift (phi L)))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift (phi L)) (var 0))
            (Syn.shift r_a) (Syn.shift (phi L)) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift (phi L)))
        (Syn.shift r_a) (Syn.shift (phi L))) ∈ theory M x :=
    ipra_fact [hL, fldΩ, hφ] => rectKrylov_cyclotomic_hbase hL fldΩ.andE₁ hφ
  have hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a (phi L))
      (matMul J₀ (op L A) r_a (phi L) (phi L)) r_a (phi L) ∈ theory M x :=
    ipra_fact [ord_q, fldΩ, hL, hbase, hω] =>
      hbase_root_of_unit_col ord_q.andE₁.andE₁ fldΩ.andE₁ (phi_positive hL)
        (rectKrylov_zero (regRep Ω r_a ζ) aΩ (phi_positive hL)) hbase
        (op_inRegAlg_cyclotomic A hL) hω
  have left₀ : matEq (matMul (inverse J₀ r_a (phi L)) J₀ (phi L) r_a (phi L))
      (identityMat (phi L)) (phi L) (phi L) ∈ theory M x :=
    ipra_fact [ord_q, fldΩ, hr_a, hL, hbase] =>
      fieldHom_computed_retraction ord_q.andE₁ fldΩ hr_a
        (rectKrylov_zero (regRep Ω r_a ζ) aΩ (phi_positive hL)) hbase
  have hSig₀ : matEq (matMul Sig J₀ r_a r_a (phi L)) J₀ r_a (phi L) ∈ theory M x :=
    ipra_fact [fldΩ, hresp, hSig_unit, hSig_ζ] =>
      rectKrylov_fixed_of_gen fldΩ.andE₁ hresp hSig_unit hSig_ζ
  have hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a (phi L) one)) r_a r_a r_a)
        Sig r_a r_a r_a) r_a r_a ∈ theory M x :=
    ipra_fact [fldΩ, hresp, hSig_ω] =>
      respects_twist_of_col fldΩ.andE₁ hresp hSig_ω
  exact radicalOrder_kummer_coprime_orbit_locks_residueTag ord_q fldΩ hN2 hL3 hA_int hA_det hcyc
    hbase hroot left₀ hSig₀ hSigω hq₂ hcop iα₂ iδ₂ hval₂ pres_q t hr htag_one ha hb

end ScalarKummerCyclotomicRadicalPackaging

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
