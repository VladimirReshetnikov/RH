import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassModulusMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetRecovery
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderPresentations
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.UnramifiedIntegralCycleFrobenius
import IPRADerivations.Foundations.GeneratedModels.ClassListLabels
import IPRADerivations.Foundations.GeneratedModels.RectangleCounting

/-! # Unconditional principal norm law and `modResidueTag` `NormTag` from an `integralCycle`

Proves the unconditional principal norm law `rem u r ≐ rem one r` (for every
divisor `r ∣ K`, `1 ≤ r`, under only `gcd r u ≐ one`) for every integral element
norm `ElementNorm M x p.enlarged.E p.d u` on ANY `p : OrderProgram` carrying an
`integralCycle p.E p.e U p.d K` — with zero `gcd r p.denom = 1` assumption and
zero ideal factorization — via a free cyclic action on the finite coset quotient
`ℤ^d / A ℤ^d`:

1. **Section 1 (`SubcycleAndEnlargedIntegralCycleTransport`)**:
   - `integralCycle_subcycle`: restricts an `integralCycle` of order `K` to any
     divisor `r ∣ K` (`1 ≤ r`) via `U^(K / r)`.
   - `enlargedCycleAction p U` and `OrderProgram.enlarged_integralCycle`:
     transports an `integralCycle` from `p` to its computed maximal overorder
     `p.enlarged` via `OrderProgram.basis_change` and `cancel_scale`.
2. **Section 2 (`FreeCyclicOrbitDivisibility`)**:
   - `free_cyclic_action_rem_eq_one`: any periodic action of period `K ≥ 1` on
     `{0, ..., u - 1}` fixing one base point `c₀` and acting freely everywhere
     else satisfies `rem u K ≐ rem one K` (via `ClassList.Cover` and
     `RectangleCounting.{rectangle_injection, rectangle_surjection}`).
3. **Section 3 (`CommutingMatrixWeightCongruence`)**:
   - `cosetDecode`, `cosetDecode_integer`, `code_cosetDecode`.
   - `commuting_cycle_weight_rem_eq_one`: if an integral matrix `A` commutes
     with an integral free-power period-`K` matrix `U` and `gcd K (weight A d) ≐ one`,
     then `rem (weight A d) K ≐ rem one K` (using `cycleDerivativeInverse` and
     `EuclidLemma.bezout_at` to prove freeness on non-zero cosets).
4. **Section 4 (`PrincipalNormTagAndConductorOrbitLocking`)**:
   - `integralCycle_enlarged_principal_norm_rem_eq_one` and
     `integralCycle_enlarged_modResidueTag_normTag`.
   - `Conductor.cyclotomicOrder_modResidueTag_normTag`.
   - `t`-free (and canonical `pres_q`/`hr`-free) upgrades of all three Wave 103
     `Conductor.radicalOrder_*_modResidueTag_at_L` theorems:
     - `Conductor.radicalOrder_eulerProjection_modResidue{,_canonical}`
     - `Conductor.radicalOrder_unimodular_orbit_locks_modResidue{,_canonical}`
     - `Conductor.radicalOrder_coprime_orbit_locks_modResidue{,_canonical}`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.CyclotomicPowerColumn (lastPower op primitiveAction)
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant (isRatField)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq matAdd_neg_cancel matAdd_zero_left
   matMul_zero_right matNeg matNeg_congr_matEq subst_matAdd zeroMat)
open LeanProofs.IPRA.Analysis.RationalCosetCode
  (code code_zero_of_product key key_distinct key_range subst_code width width_size)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (commutes freePowers freePowers_at integralCycle orbitSum orbit_succ orbit_zero
   power power_intertwine power_mul power_of_matEq power_succ power_zero
   primitive primitive_succ primitive_zero subst_power)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct (respects)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_refl rationalEq_trans)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (projection)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (adj weight subst_weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect integer_add integer_identity integer_mul integer_neg integer_power
   integer_regular integer_zero subst_integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalKernelProduct (cancel_left)
open LeanProofs.IPRA.Analysis.RationalLatticeBox
  (readRect readRect_integer subst_readRect)
open LeanProofs.IPRA.Analysis.RationalLevelBasis (cancel_scale)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (determinant_congr_matEq determinant_matMul identityMat matEq matEq_of_eq matEq_refl
   matEq_symm matEq_trans matMul matMul_assoc matMul_congr_left matMul_congr_right
   matMul_id_left subst_identityMat subst_matEq subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity
  (matMul_add_right matMul_neg_right)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right subst_scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matMul_sub_left matMul_sub_right matSub matSub_congr_matEq matSub_self subst_matSub)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation
  (nat_scale_add nat_scale_congr nat_scale_mul regular_power)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero nonzero_mul_iff subst_nonzero)
open LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder (nonzero_of_rationalEq)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding
  (determinant subst_determinant)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algCoords algMul inRegAlg inRegAlg_regRep isRatAlg regRep regRep_algMul
   regRep_congr_matEq regRep_scale stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (blockPowerAction embedOver embedOver_spec inst2_modResidueTag
   kummerLagrangeInv kummerLagrangeScale lagrangeProd modResidueTag
   modResidueTag_normTag rectKrylov)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedPreimage bounded_preimage_spec subst_boundedPreimage)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_lt)
open LeanProofs.IPRA.Foundations.GeneratedModels
  (ClassList mem_or_iff of_derivation rectangle_injection rectangle_surjection theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (term_induction)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Sub-cycles and enlarged-order transport of integralCycle
-- ============================================================================

section SubcycleAndEnlargedIntegralCycleTransport

private theorem power_id_w104 {n : ℕ} {Γ : List (Fm PTm n)} (d k : PTm n) :
    Γ ⊢[PRAAx] matEq (power (identityMat d) d k) (identityMat d) d d := by
  ipra_binduct k using [subst_matEq, subst_power, subst_identityMat]
  · exact matEq_of_eq (power_zero (identityMat d) d)
  · ipra_step [ih] using [subst_matEq, subst_power, subst_identityMat]
    ipra_scope j sh Δ
    exact ipra_chain matEq_trans [
      matEq_of_eq (power_succ (identityMat (sh d)) (sh d) j),
      matMul_congr_right (identityMat (sh d)) (sh d) (sh d) (sh d) ih,
      matMul_id_left (identityMat (sh d)) (sh d) (sh d)]

/-- Restricts an `integralCycle` of order `K` to any divisor `r ∣ K` (`1 ≤ r`)
via `U^(K / r)`. -/
theorem integralCycle_subcycle {n : ℕ} {Γ : List (Fm PTm n)} {E e U d K r : PTm n}
    (hAlg : Γ ⊢[PRAAx] isRatAlg E e d)
    (hK : Γ ⊢[PRAAx] le one K)
    (_hr1 : Γ ⊢[PRAAx] le one r)
    (hrK : Γ ⊢[PRAAx] dvd r K)
    (hcyc : Γ ⊢[PRAAx] integralCycle E e U d K) :
    Γ ⊢[PRAAx] integralCycle E e (power U d (quo K r)) d r := by
  let q := quo K r
  let Ur := power U d q
  have hfac : Γ ⊢[PRAAx] K ≐ r * q := factor_of_dvd hrK
  have hq1 : Γ ⊢[PRAAx] le one q := by
    refine .orE (zero_or_succ q) ?_ ?_
    · have hK0 : ((q ≐ zero) :: Γ) ⊢[PRAAx] K ≐ zero :=
        hfac.wk.eqTrans ((congrMul (.eqRefl r) Prf.hyp0).eqTrans (mul_zero r))
      exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hK0 hK.wk) (zero_le _)))
    · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (by ipra_le!)
  have hreg : Γ ⊢[PRAAx] inRegAlg E e d Ur := regular_power q hAlg hcyc.andE₁
  have hint : Γ ⊢[PRAAx] integerRect Ur d d := integer_power q hcyc.andE₂.andE₁
  have hper : Γ ⊢[PRAAx] matEq (power Ur d r) (identityMat d) d d := by
    have h1 := power_mul (Γ := Γ) U d q r
    have h2 : Γ ⊢[PRAAx] matEq (power U d (r * q)) (power U d K) d d := by
      ipra_rw [hfac] using [subst_matEq, subst_power]
      exact matEq_refl _ _ _
    exact ipra_chain matEq_trans [h1, h2, hcyc.andE₂.andE₂.andE₁]
  have hfree : Γ ⊢[PRAAx] freePowers Ur d r := by
    unfold freePowers
    ipra_enter [hj1, hjr] with [hK, hfac, hq1, hcyc] using
      [subst_nonzero, subst_determinant, subst_matSub, subst_power, subst_identityMat,
       RationalCyclicAction.subst_freePowers]
    ipra_scope j sh Δ
    have hpm : Δ ⊢[PRAAx] matEq (power (power (sh U) (sh d) (sh q)) (sh d) j)
        (power (sh U) (sh d) (j * sh q)) (sh d) (sh d) :=
      power_mul (Γ := Δ) (sh U) (sh d) (sh q) j
    have hjq1 : Δ ⊢[PRAAx] le one (j * sh q) :=
      Common.one_le_mul j (sh q) hj1 hq1
    have hjqK : Δ ⊢[PRAAx] lt (j * sh q) (sh K) := by
      have h1 : Δ ⊢[PRAAx] le (succ j * sh q) (sh r * sh q) :=
        Common.mul_le_mul hjr (le_refl (sh q))
      have h2 : Δ ⊢[PRAAx] le (succ (j * sh q)) (succ j * sh q) :=
        le_congr ((add_succ _ zero).eqTrans (congrSucc (add_zero _)))
          (succ_mul j (sh q)).eqSymm
          (add_le_add_left (j * sh q) hq1)
      exact le_congr (.eqRefl _) hfac.eqSymm (le_trans h2 h1)
    have hUr : sh Ur = power (sh U) (sh d) (sh q) := by
      change Syn.shift (power U d q) = power (Syn.shift U) (Syn.shift d) (Syn.shift q)
      exact subst_power (fun i => var i.succ) U d q
    have hnz := freePowers_at hcyc.andE₂.andE₂.andE₂ hjq1 hjqK
    have hsub : Δ ⊢[PRAAx] matEq
        (matSub (power (sh Ur) (sh d) j) (identityMat (sh d)) (sh d) (sh d))
        (matSub (power (sh U) (sh d) (j * sh q)) (identityMat (sh d)) (sh d) (sh d))
        (sh d) (sh d) := by
      rw [hUr]
      exact matSub_congr_matEq hpm (matEq_refl (identityMat (sh d)) (sh d) (sh d))
    exact nonzero_of_rationalEq hnz (determinant_congr_matEq _ _ (sh d) hsub)
  exact .andI hreg (.andI hint (.andI hper hfree))

private theorem scaled_basis_intertwine {n : ℕ} {Γ : List (Fm PTm n)} {E₁ G U₁ U₂ u₀ v₀ C d : PTm n}
    (hC : Γ ⊢[PRAAx] le one C)
    (hch : Γ ⊢[PRAAx] matEq (scaleMat (natCode C) (matMul G U₂ d d d) d d)
      (matMul (regRep E₁ d (matMul G v₀ d d one)) G d d d) d d)
    (hGv : Γ ⊢[PRAAx] matEq (matMul G v₀ d d one) (scaleMat (natCode C) u₀ d one) d one)
    (hU₁ : Γ ⊢[PRAAx] matEq U₁ (regRep E₁ d u₀) d d) :
    Γ ⊢[PRAAx] matEq (matMul G U₂ d d d) (matMul U₁ G d d d) d d := by
  apply cancel_scale hC
  exact ipra_chain matEq_trans [
    hch,
    matMul_congr_left G d d d (ipra_chain matEq_trans [
      regRep_congr_matEq hGv,
      regRep_scale (natCode C) E₁ d u₀,
      scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm hU₁)]),
    scaleMat_mul_right (natCode C) U₁ G d d d]

private theorem integralCycle_of_intertwine {n : ℕ} {Γ : List (Fm PTm n)} {E₁ e₁ E₂ e₂ U₁ U₂ G d K : PTm n}
    (hreg₂ : Γ ⊢[PRAAx] inRegAlg E₂ e₂ d U₂)
    (hint₂ : Γ ⊢[PRAAx] integerRect U₂ d d)
    (hG_nz : Γ ⊢[PRAAx] nonzero (determinant G d))
    (hint : Γ ⊢[PRAAx] matEq (matMul G U₂ d d d) (matMul U₁ G d d d) d d)
    (hcyc₁ : Γ ⊢[PRAAx] integralCycle E₁ e₁ U₁ d K) :
    Γ ⊢[PRAAx] integralCycle E₂ e₂ U₂ d K := by
  have hper : Γ ⊢[PRAAx] matEq (power U₂ d K) (identityMat d) d d := by
    have hmul_eq : Γ ⊢[PRAAx] matEq (matMul G (power U₂ d K) d d d) G d d :=
      matEq_trans (matEq_symm (power_intertwine K (matEq_symm hint)))
        (matEq_trans (matMul_congr_left G d d d hcyc₁.andE₂.andE₂.andE₁)
          (matMul_id_left G d d))
    have hinv := RationalPositiveDefiniteInverse.ratInv_mul_left G d hG_nz
    exact matEq_trans (matEq_symm (matMul_id_left (power U₂ d K) d d))
      (matEq_trans (matMul_congr_left (power U₂ d K) d d d (matEq_symm hinv))
        (matEq_trans (matMul_assoc (RationalPositiveDefiniteInverse.ratInv G d) G
            (power U₂ d K) d d d d)
          (matEq_trans (matMul_congr_right (RationalPositiveDefiniteInverse.ratInv G d)
              d d d hmul_eq) hinv)))
  have hfree : Γ ⊢[PRAAx] freePowers U₂ d K := by
    unfold freePowers
    ipra_enter [hj1, hjK] with [hint, hG_nz, hcyc₁] using
      [subst_nonzero, subst_determinant, subst_matSub, subst_power, subst_identityMat,
       RationalCyclicAction.subst_freePowers]
    ipra_scope j sh Δ
    have hU_nz : Δ ⊢[PRAAx] nonzero
        (determinant (matSub (power (sh U₁) (sh d) j) (identityMat (sh d)) (sh d) (sh d)) (sh d)) :=
      freePowers_at hcyc₁.andE₂.andE₂.andE₂ hj1 hjK
    let B₂ := matSub (power (sh U₂) (sh d) j) (identityMat (sh d)) (sh d) (sh d)
    let B₁ := matSub (power (sh U₁) (sh d) j) (identityMat (sh d)) (sh d) (sh d)
    have hsub_int : Δ ⊢[PRAAx] matEq
        (matMul (sh G) B₂ (sh d) (sh d) (sh d))
        (matMul B₁ (sh G) (sh d) (sh d) (sh d)) (sh d) (sh d) :=
      ipra_chain matEq_trans [
        matMul_sub_right (sh G) (power (sh U₂) (sh d) j) (identityMat (sh d))
          (sh d) (sh d) (sh d),
        matSub_congr_matEq (matEq_symm (power_intertwine j (matEq_symm hint)))
          (matEq_trans (RationalMatrixAlgebra.matMul_id_right (sh G) (sh d) (sh d))
            (matEq_symm (matMul_id_left (sh G) (sh d) (sh d)))),
        matEq_symm (matMul_sub_left (power (sh U₁) (sh d) j) (identityMat (sh d)) (sh G)
          (sh d) (sh d) (sh d))]
    have hd1 : Δ ⊢[PRAAx] _ := determinant_matMul (sh G) B₂ (sh d)
    have hd2 : Δ ⊢[PRAAx] _ := determinant_congr_matEq (matMul (sh G) B₂ (sh d) (sh d) (sh d))
      (matMul B₁ (sh G) (sh d) (sh d) (sh d)) (sh d) hsub_int
    have hd3 : Δ ⊢[PRAAx] _ := determinant_matMul B₁ (sh G) (sh d)
    have hdet_eq : Δ ⊢[PRAAx] RationalArgmin.rationalEq
        (RationalArithmetic.multiply (determinant (sh G) (sh d)) (determinant B₂ (sh d)))
        (RationalArithmetic.multiply (determinant B₁ (sh d)) (determinant (sh G) (sh d))) :=
      rationalEq_trans (RationalDivision.rationalEq_symm hd1) (rationalEq_trans hd2 hd3)
    have hprod_nz := (nonzero_mul_iff (determinant B₁ (sh d)) (determinant (sh G) (sh d))).iffMpr
      (.andI hU_nz hG_nz)
    have hdet_nz : Δ ⊢[PRAAx] nonzero
        (RationalArithmetic.multiply (determinant (sh G) (sh d)) (determinant B₂ (sh d))) :=
      nonzero_of_rationalEq hprod_nz hdet_eq
    exact ((nonzero_mul_iff (determinant (sh G) (sh d)) (determinant B₂ (sh d))).iffMp hdet_nz).andE₂
  exact .andI hreg₂ (.andI hint₂ (.andI hper hfree))

/-- Transport of a regular-algebra operator `U` on `p` to `p.enlarged` via `embedOver`. -/
def enlargedCycleAction (p : OrderProgram) (U : PTm 1) : PTm 1 :=
  regRep p.enlarged.E p.d (embedOver p (algCoords U p.e p.d))

/-- Transports an `integralCycle` from `p` to its computed maximal overorder `p.enlarged`
with zero coprimality restriction on `p.denom`. -/
theorem OrderProgram.enlarged_integralCycle {Γ₁ : List (Fm PTm 1)}
    (p : OrderProgram) {U K : PTm 1}
    (ordP : Γ₁ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (hcyc : Γ₁ ⊢[PRAAx] integralCycle p.E p.e U p.d K) :
    Γ₁ ⊢[PRAAx] integralCycle p.enlarged.E p.enlarged.e (enlargedCycleAction p U) p.d K := by
  have ordE := OrderProgram.enlarged_data (p := p) ordP
  have b := OrderProgram.basis_data (p := p) ordP
  have hC : Γ₁ ⊢[PRAAx] le one p.denom := (OrderProgram.chosen (p := p) ordP).andE₂.andE₁
  have iu₀ : Γ₁ ⊢[PRAAx] integerRect (algCoords U p.e p.d) p.d one :=
    integer_mul hcyc.andE₂.andE₁ ordP.andE₂.andE₂.andE₁
  have hspec := embedOver_spec ordP iu₀
  have hch := OrderProgram.basis_change (p := p) (embedOver p (algCoords U p.e p.d)) ordP
  have hch' : Γ₁ ⊢[PRAAx] matEq
      (scaleMat (natCode p.denom) (matMul p.basis (enlargedCycleAction p U) p.d p.d p.d) p.d p.d)
      (matMul (regRep p.E p.d (matMul p.basis (embedOver p (algCoords U p.e p.d)) p.d p.d one))
        p.basis p.d p.d p.d) p.d p.d :=
    matEq_trans (matEq_symm (scaleMat_mul_right (natCode p.denom) p.basis (enlargedCycleAction p U) p.d p.d p.d)) hch
  have hint := scaled_basis_intertwine hC hch' hspec.andE₂ hcyc.andE₁
  exact integralCycle_of_intertwine
    (inRegAlg_regRep p.enlarged.E p.enlarged.e p.d _ ordE.andE₁.andE₁.andE₁)
    (integer_regular ordE.andE₂.andE₁ hspec.andE₁)
    b.andE₂.andE₁ hint hcyc

end SubcycleAndEnlargedIntegralCycleTransport

-- ============================================================================
-- Section 2: Free cyclic orbit divisibility on finite intervals
-- ============================================================================

section FreeCyclicOrbitDivisibility

private def skipAt {n : ℕ} (c₀ i : PTm n) : PTm n :=
  i + monus one (monus c₀ i)

private def unskipAt {n : ℕ} (c₀ c : PTm n) : PTm n :=
  monus c (monus one (monus c₀ c))

private theorem skipAt_lt_branch {n : ℕ} {Γ : List (Fm PTm n)} {c₀ i : PTm n}
    (h : Γ ⊢[PRAAx] lt i c₀) : Γ ⊢[PRAAx] skipAt c₀ i ≐ i := by
  have hm : Γ ⊢[PRAAx] le one (monus c₀ i) := by
    have h1 : Γ ⊢[PRAAx] le (succ i) c₀ := h
    have h2 : Γ ⊢[PRAAx] c₀ ≐ succ i + monus c₀ (succ i) := eq_add_of_le h1
    have h3 : Γ ⊢[PRAAx] monus c₀ i ≐ succ (monus c₀ (succ i)) := by
      have hs : Γ ⊢[PRAAx] c₀ ≐ i + succ (monus c₀ (succ i)) :=
        h2.eqTrans (by ipra_ring)
      exact (congrMonus hs (.eqRefl i)).eqTrans (add_monus' (succ (monus c₀ (succ i))) i)
    exact le_congr (.eqRefl one) h3.eqSymm (by ipra_le!)
  have hz : Γ ⊢[PRAAx] monus one (monus c₀ i) ≐ zero := hm
  exact (congrAdd (.eqRefl i) hz).eqTrans (add_zero i)

private theorem skipAt_ge_branch {n : ℕ} {Γ : List (Fm PTm n)} {c₀ i : PTm n}
    (h : Γ ⊢[PRAAx] le c₀ i) : Γ ⊢[PRAAx] skipAt c₀ i ≐ succ i := by
  have hm : Γ ⊢[PRAAx] monus c₀ i ≐ zero := h
  exact (congrAdd (.eqRefl i) ((congrMonus (.eqRefl one) hm).eqTrans (monus_zero one))).eqTrans
    ((add_succ i zero).eqTrans (congrSucc (add_zero i)))

private theorem unskipAt_lt_branch {n : ℕ} {Γ : List (Fm PTm n)} {c₀ c : PTm n}
    (h : Γ ⊢[PRAAx] lt c c₀) : Γ ⊢[PRAAx] unskipAt c₀ c ≐ c := by
  have hm : Γ ⊢[PRAAx] le one (monus c₀ c) := by
    have h2 : Γ ⊢[PRAAx] c₀ ≐ succ c + monus c₀ (succ c) := eq_add_of_le h
    have h3 : Γ ⊢[PRAAx] monus c₀ c ≐ succ (monus c₀ (succ c)) := by
      have hs : Γ ⊢[PRAAx] c₀ ≐ c + succ (monus c₀ (succ c)) := h2.eqTrans (by ipra_ring)
      exact (congrMonus hs (.eqRefl c)).eqTrans (add_monus' (succ (monus c₀ (succ c))) c)
    exact le_congr (.eqRefl one) h3.eqSymm (by ipra_le!)
  exact (congrMonus (.eqRefl c) (hm)).eqTrans (monus_zero c)

private theorem unskipAt_ge_branch {n : ℕ} {Γ : List (Fm PTm n)} {c₀ c : PTm n}
    (h : Γ ⊢[PRAAx] le c₀ c) : Γ ⊢[PRAAx] unskipAt c₀ c ≐ pred c := by
  have hm : Γ ⊢[PRAAx] monus c₀ c ≐ zero := h
  exact (congrMonus (.eqRefl c) ((congrMonus (.eqRefl one) hm).eqTrans (monus_zero one))).eqTrans ((monus_succ c zero).eqTrans (congrPred (monus_zero c)))

private theorem skipAt_spec {n : ℕ} {Γ : List (Fm PTm n)} {u c₀ i : PTm n}
    (hc₀ : Γ ⊢[PRAAx] lt c₀ u) (hi : Γ ⊢[PRAAx] lt i (pred u)) :
    Γ ⊢[PRAAx] lt (skipAt c₀ i) u ⋏ neg (skipAt c₀ i ≐ c₀) ⋏
      (unskipAt c₀ (skipAt c₀ i) ≐ i) := by
  have hu_pos : Γ ⊢[PRAAx] u ≐ succ (pred u) := Common.pos_of_one_le (le_trans (by ipra_le!) hc₀)
  refine .orE (lt_or_le i c₀) ?_ ?_
  · let Δ1 := lt i c₀ :: Γ
    have hs : Δ1 ⊢[PRAAx] skipAt c₀ i ≐ i := skipAt_lt_branch Prf.hyp0
    have hlt_u : Δ1 ⊢[PRAAx] lt (skipAt c₀ i) u :=
      lt_congr hs.eqSymm hu_pos.wk.eqSymm (lt_of_lt_of_le hi.wk (le_succ_self (pred u)))
    have hne : Δ1 ⊢[PRAAx] neg (skipAt c₀ i ≐ c₀) :=
      .impI (lt_irrefl _ _ (lt_congr (hs.wk.eqSymm.eqTrans Prf.hyp0) (.eqRefl c₀) Prf.hyp1))
    have hinv : Δ1 ⊢[PRAAx] unskipAt c₀ (skipAt c₀ i) ≐ i :=
      (congrMonus hs (.eqRefl _)).eqTrans
        ((congrMonus (.eqRefl i) (congrMonus (.eqRefl one) (congrMonus (.eqRefl c₀) hs))).eqTrans
          (unskipAt_lt_branch Prf.hyp0))
    exact .andI hlt_u (.andI hne hinv)
  · let Δ1 := le c₀ i :: Γ
    have hs : Δ1 ⊢[PRAAx] skipAt c₀ i ≐ succ i := skipAt_ge_branch Prf.hyp0
    have hlt_u : Δ1 ⊢[PRAAx] lt (skipAt c₀ i) u :=
      lt_congr hs.eqSymm hu_pos.wk.eqSymm ((succ_monus_succ (succ i) (pred u)).eqTrans hi.wk)
    have hlt_c : Δ1 ⊢[PRAAx] lt c₀ (succ i) := lt_of_le_of_lt Prf.hyp0 (le_refl (succ i))
    have hne : Δ1 ⊢[PRAAx] neg (skipAt c₀ i ≐ c₀) :=
      .impI (lt_irrefl _ _ (lt_congr (.eqRefl c₀) (hs.wk.eqSymm.eqTrans Prf.hyp0) hlt_c.wk))
    have hinv : Δ1 ⊢[PRAAx] unskipAt c₀ (skipAt c₀ i) ≐ i :=
      (congrMonus hs (congrMonus (.eqRefl one) (congrMonus (.eqRefl c₀) hs))).eqTrans
        ((unskipAt_ge_branch (le_of_lt hlt_c)).eqTrans (pred_succ i))
    exact .andI hlt_u (.andI hne hinv)

private theorem unskipAt_spec {n : ℕ} {Γ : List (Fm PTm n)} {u c₀ c : PTm n}
    (hc₀ : Γ ⊢[PRAAx] lt c₀ u) (hc : Γ ⊢[PRAAx] lt c u) (hne : Γ ⊢[PRAAx] neg (c ≐ c₀)) :
    Γ ⊢[PRAAx] lt (unskipAt c₀ c) (pred u) ⋏ (skipAt c₀ (unskipAt c₀ c) ≐ c) := by
  have hu_pos : Γ ⊢[PRAAx] u ≐ succ (pred u) := Common.pos_of_one_le (le_trans (by ipra_le!) hc₀)
  refine .orE (lt_or_le c c₀) ?_ ?_
  · let Δ1 := lt c c₀ :: Γ
    have hu : Δ1 ⊢[PRAAx] unskipAt c₀ c ≐ c := unskipAt_lt_branch Prf.hyp0
    have hlt_pu : Δ1 ⊢[PRAAx] lt c (pred u) :=
      lt_of_lt_of_le Prf.hyp0 ((succ_monus_succ c₀ (pred u)).eqSymm.eqTrans (le_congr (.eqRefl (succ c₀)) hu_pos.wk hc₀.wk))
    have hinv : Δ1 ⊢[PRAAx] skipAt c₀ (unskipAt c₀ c) ≐ c :=
      (congrAdd hu (congrMonus (.eqRefl one) (congrMonus (.eqRefl c₀) hu))).eqTrans
        (skipAt_lt_branch Prf.hyp0)
    exact .andI (lt_congr hu.eqSymm (.eqRefl (pred u)) hlt_pu) hinv
  · let Δ1 := le c₀ c :: Γ
    have hgt : Δ1 ⊢[PRAAx] lt c₀ c := by
      refine .orE (lt_or_le c₀ c) ?_ ?_
      · exact Prf.hyp0
      · exact .botE _ (hne.wk.wk.impE (le_antisymm Prf.hyp0 Prf.hyp1))
    -- Wait: lt_or_le gives lt c₀ c ∨ le c c₀; use lt_or_le c₀ c!
    have hc_pos : Δ1 ⊢[PRAAx] c ≐ succ (pred c) :=
      Common.pos_of_one_le (le_trans (by ipra_le!) hgt)
    have hge_pc : Δ1 ⊢[PRAAx] le c₀ (pred c) :=
      (succ_monus_succ c₀ (pred c)).eqSymm.eqTrans (le_congr (.eqRefl (succ c₀)) hc_pos hgt)
    have hu : Δ1 ⊢[PRAAx] unskipAt c₀ c ≐ pred c := unskipAt_ge_branch Prf.hyp0
    have hlt_pu : Δ1 ⊢[PRAAx] lt (pred c) (pred u) :=
      (succ_monus_succ (succ (pred c)) (pred u)).eqSymm.eqTrans (le_congr (congrSucc hc_pos) hu_pos.wk hc.wk)
    have hinv : Δ1 ⊢[PRAAx] skipAt c₀ (unskipAt c₀ c) ≐ c :=
      (congrAdd hu (congrMonus (.eqRefl one) (congrMonus (.eqRefl c₀) hu))).eqTrans
        ((skipAt_ge_branch hge_pc).eqTrans hc_pos.eqSymm)
    exact .andI (lt_congr hu.eqSymm (.eqRefl (pred u)) hlt_pu) hinv

private def natAbsd {n : ℕ} (a b : PTm n) : PTm n := monus a b + monus b a

private theorem subst_natAbsd {n m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (natAbsd a b) = natAbsd (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [natAbsd, PTm.subst_add, PTm.subst_monus]

private def orbitHitTest (act : PTm 3) : PTm 3 :=
  natAbsd (inst3 act (var 0) (fstT (var 1)) (var 2)) (sndT (var 1))

private theorem orbitHitTest_at {n : ℕ} {Γ : List (Fm PTm n)}
    (act : PTm 3) (j v w y : PTm n) :
    Γ ⊢[PRAAx] inst3 (orbitHitTest act) j (pairT v w) y ≐ natAbsd (inst3 act j v y) w := by
  have hsub : inst3 (orbitHitTest act) j (pairT v w) y =
      natAbsd (inst3 act j (fstT (pairT v w)) y) (sndT (pairT v w)) := by
    change Syn.subst ![j, pairT v w, y] (orbitHitTest act) = _
    simp only [orbitHitTest, subst_natAbsd, subst_inst3, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  rw [hsub]
  have hf : Γ ⊢[PRAAx] inst3 act j (fstT (pairT v w)) y ≐ inst3 act j v y :=
    congrInst3 act (.eqRefl j) (fst_pair (Γ := Γ) v w) (.eqRefl y)
  have hs : Γ ⊢[PRAAx] sndT (pairT v w) ≐ w := snd_pair (Γ := Γ) v w
  exact congrAdd (congrMonus hf hs) (congrMonus hs hf)

private def orbitMissTest (act : PTm 3) (K : PTm 1) : PTm 3 :=
  monus (succ (Foundations.GeneratedModels.FirstZeroTest.first (orbitHitTest act)
      (inst1 K (var 2)) (pairT (var 0) (var 1)) (var 2)))
    (inst1 K (var 2))

private theorem orbitMissTest_at (act : PTm 3) (K v w : PTm 1) :
    inst3 (orbitMissTest act K) v w (var 0) =
      monus (succ (Foundations.GeneratedModels.FirstZeroTest.first (orbitHitTest act)
        K (pairT v w) (var 0))) K := by
  change Syn.subst ![v, w, var 0] (orbitMissTest act K) = _
  simp only [orbitMissTest, PTm.subst_monus, PTm.subst_succ,
    Foundations.GeneratedModels.FirstZeroTest.subst_first, subst_inst1, subst_pairT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inst1_var]

private theorem natAbsd_eq_zero_iff_w104 {n : ℕ} {Γ : List (Fm PTm n)} {a b : PTm n} :
    (Γ ⊢[PRAAx] natAbsd a b ≐ zero) ↔ (Γ ⊢[PRAAx] a ≐ b) := by
  constructor
  · intro h
    unfold natAbsd at h
    refine .orE (lt_or_le a b) ?_ ?_
    · have h1 : (lt a b :: Γ) ⊢[PRAAx] monus b a ≐ zero :=
        le_antisymm (le_congr (.eqRefl _) h.wk (le_add_left (monus b a) (monus a b))) (zero_le _)
      exact ((eq_add_of_le (le_of_lt Prf.hyp0)).eqTrans
        ((congrAdd (.eqRefl a) h1).eqTrans (add_zero a))).eqSymm
    · have h1 : (le b a :: Γ) ⊢[PRAAx] monus a b ≐ zero :=
        le_antisymm (le_congr (.eqRefl _) h.wk (le_add_right (monus a b) (monus b a))) (zero_le _)
      exact (eq_add_of_le Prf.hyp0).eqTrans
        ((congrAdd (.eqRefl b) h1).eqTrans (add_zero b))
  · intro h
    unfold natAbsd
    exact (congrAdd (congrMonus h (.eqRefl b)) (congrMonus (.eqRefl b) h)).eqTrans
      ((congrAdd (monus_self b) (monus_self b)).eqTrans (add_zero zero))

private theorem orbitMiss_iff {M : PRAModel} {x : M.V} (act : PTm 3) (K v w : PTm 1) :
    Foundations.GeneratedModels.FirstCover.Matches M x (orbitMissTest act K) (var 0) v w ↔
      ∃ j, lt j K ∈ theory M x ∧ (inst3 act j v (var 0) ≐ w) ∈ theory M x := by
  unfold Foundations.GeneratedModels.FirstCover.Matches
  rw [orbitMissTest_at]
  let jstar := Foundations.GeneratedModels.FirstZeroTest.first (orbitHitTest act) K (pairT v w) (var 0)
  have hiff := Foundations.GeneratedModels.FirstZeroTest.first_iff
    (M := M) (x := x) (T := orbitHitTest act) (J := K) (l := pairT v w) (y := var 0)
    (t := K) (of_derivation .nil (le_refl K))
  constructor
  · intro hle
    have hlt : lt jstar K ∈ theory M x := hle
    refine ⟨jstar, hlt, ?_⟩
    ipra_derive [hlt]
    have h0 := (Foundations.GeneratedModels.FirstZeroTest.first_spec
      (orbitHitTest act) K (pairT v w) (var 0) zero).andE₂.andE₁.impE hlt
    exact natAbsd_eq_zero_iff_w104.mp ((orbitHitTest_at act jstar v w (var 0)).eqSymm.eqTrans h0)
  · rintro ⟨j, hj, heq⟩
    have h0 : (inst3 (orbitHitTest act) j (pairT v w) (var 0) ≐ zero) ∈ theory M x :=
      ipra_fact [heq] => (orbitHitTest_at act j v w (var 0)).eqTrans (natAbsd_eq_zero_iff_w104.mpr heq)
    rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_le jstar K)) with hlt | hge
    · exact hlt
    · exact False.elim (hiff.mp hge j hj h0)

/-- Any periodic action of period `K ≥ 1` on `{0, ..., u - 1}` fixing a single
base point `c₀` and acting freely everywhere else forces `rem u K ≐ rem one K`. -/
theorem free_cyclic_action_rem_eq_one {M : PRAModel} {x : M.V}
    {u K c₀ : PTm 1} (act : PTm 3)
    (hu : le one u ∈ theory M x)
    (hK : le one K ∈ theory M x)
    (hc₀ : lt c₀ u ∈ theory M x)
    (hinto : ∀ j c, lt c u ∈ theory M x → lt (inst3 act j c (var 0)) u ∈ theory M x)
    (hzero : ∀ c, lt c u ∈ theory M x → (inst3 act zero c (var 0) ≐ c) ∈ theory M x)
    (hadd : ∀ i j c, lt c u ∈ theory M x →
      (inst3 act (i + j) c (var 0) ≐ inst3 act i (inst3 act j c (var 0)) (var 0)) ∈ theory M x)
    (hper : ∀ c, lt c u ∈ theory M x → (inst3 act K c (var 0) ≐ c) ∈ theory M x)
    (hfix0 : ∀ j, (inst3 act j c₀ (var 0) ≐ c₀) ∈ theory M x)
    (hfree : ∀ c j, lt c u ∈ theory M x → (c ≐ c₀) ∉ theory M x →
      le one j ∈ theory M x → lt j K ∈ theory M x →
      (inst3 act j c (var 0) ≐ c) ∉ theory M x) :
    (rem u K ≐ rem one K) ∈ theory M x := by
  have hmul_per : ∀ c q, lt c u ∈ theory M x → (inst3 act (K * q) c (var 0) ≐ c) ∈ theory M x := by
    intro c q hc
    let ψ : Fm PTm 2 := (inst3 act (Syn.shift K * var 0) (Syn.shift c) (var 1) ≐ Syn.shift c)
    have hsub (t : PTm 1) : ψ.subst (Syn.inst t) = (inst3 act (K * t) c (var 0) ≐ c) := by
      simp only [ψ, Fm.subst_eq, subst_inst3, PTm.subst_mul, Syn.subst_inst_shift,
        Syn.subst_var, Syn.inst_zero]; rfl
    have hb : ψ.subst (Syn.inst zero) ∈ theory M x := by
      rw [hsub zero]
      have hz := hzero c hc
      ipra_derive [hz]
      exact (congrInst3 act (mul_zero K) (.eqRefl c) (.eqRefl (var 0))).eqTrans hz
    have hs : ∀ t, ψ.subst (Syn.inst t) ∈ theory M x → ψ.subst (Syn.inst (succ t)) ∈ theory M x := by
      intro t ht
      rw [hsub t] at ht
      rw [hsub (succ t)]
      have h1 := hadd K (K * t) c hc
      have h2 := hper c hc
      ipra_derive [ht, h1, h2]
      exact (congrInst3 act (by ipra_ring : _ ⊢[PRAAx] K * succ t ≐ K + K * t)
        (.eqRefl c) (.eqRefl (var 0))).eqTrans
        (h1.eqTrans ((congrInst3 act (.eqRefl K) ht (.eqRefl (var 0))).eqTrans h2))
    have hr := term_induction M x ψ trivial hb hs q
    rwa [hsub q] at hr
  have hmod : ∀ j c, lt c u ∈ theory M x →
      (inst3 act j c (var 0) ≐ inst3 act (rem j K) c (var 0)) ∈ theory M x := by
    intro j c hc
    have h1 := hadd (rem j K) (K * quo j K) c hc
    have h2 := hmul_per c (quo j K) hc
    ipra_derive [h1, h2]
    exact (congrInst3 act
      ((div_mod_eq j K).eqTrans (add_comm (K * quo j K) (rem j K)))
      (.eqRefl c) (.eqRefl (var 0))).eqTrans
      (h1.eqTrans (congrInst3 act (.eqRefl (rem j K)) h2 (.eqRefl (var 0))))
  let P : PTm 1 → Prop := fun c => lt c u ∈ theory M x ∧ (c ≐ c₀) ∉ theory M x
  have hsymm_act : ∀ j v w, lt v u ∈ theory M x → lt j K ∈ theory M x →
      (inst3 act j v (var 0) ≐ w) ∈ theory M x →
      ∃ j', lt j' K ∈ theory M x ∧ (inst3 act j' w (var 0) ≐ v) ∈ theory M x := by
    intro j v w hv hj heq
    let j' := rem (monus K j) K
    have hj'_lt : lt j' K ∈ theory M x :=
      ipra_fact [hK] => (div_mod_at (x := monus K j) (Common.pos_of_one_le hK)).andE₂
    have hm := hmod (monus K j) w (by
      have hvw := hinto j v hv
      exact ipra_fact [hvw, heq] => lt_congr heq (.eqRefl u) hvw)
    have ha := hadd (monus K j) j v hv
    have hp := hper v hv
    refine ⟨j', hj'_lt, ?_⟩
    ipra_derive [hj, heq, hm, ha, hp]
    have hsum : _ ⊢[PRAAx] monus K j + j ≐ K :=
      (add_comm (monus K j) j).eqTrans (eq_add_of_le (le_of_lt hj)).eqSymm
    exact hm.eqSymm.eqTrans
      ((congrInst3 act (.eqRefl _) heq.eqSymm (.eqRefl (var 0))).eqTrans
        (ha.eqSymm.eqTrans ((congrInst3 act hsum (.eqRefl v) (.eqRefl (var 0))).eqTrans hp)))
  have hP_act : ∀ j c, P c → P (inst3 act j c (var 0)) := by
    intro j c ⟨hc, hne⟩
    refine ⟨hinto j c hc, fun heq0 => ?_⟩
    have hjr : lt (rem j K) K ∈ theory M x :=
      ipra_fact [hK] => (div_mod_at (x := j) (Common.pos_of_one_le hK)).andE₂
    have heqr : (inst3 act (rem j K) c (var 0) ≐ c₀) ∈ theory M x :=
      ipra_fact [h := hmod j c hc, heq0] => h.eqSymm.eqTrans heq0
    obtain ⟨j', _, hback⟩ := hsymm_act (rem j K) c c₀ hc hjr heqr
    have hf0 := hfix0 j'
    exact hne (ipra_fact [hback, hf0] => hback.eqSymm.eqTrans hf0)
  let skipRows : PTm 2 := skipAt (inst1 c₀ (var 1)) (var 0)
  have hskip_at (i : PTm 1) : ClassList.read skipRows i = skipAt c₀ i := by
    change Syn.subst ![i, var 0] (skipAt (inst1 c₀ (var 1)) (var 0)) = _
    simp only [skipAt, PTm.subst_add, PTm.subst_monus, InductTactics.subst_one,
      subst_inst1, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]
  let C : ClassList := ⟨pred u, skipRows, orbitMissTest act K⟩
  have hcov : C.Cover M x P := {
    valid := by
      intro i hi
      rw [hskip_at]
      have sp := ipra_fact [hc₀, hi] => skipAt_spec hc₀ hi
      exact ⟨ipra_fact [sp] => sp.andE₁,
        Foundations.GeneratedModels.mem_neg_iff.mp (ipra_fact [sp] => sp.andE₂.andE₁)⟩
    complete := by
      intro c ⟨hc, hne⟩
      have hneg := Foundations.GeneratedModels.mem_neg_iff.mpr hne
      have sp := ipra_fact [hc₀, hc, hneg] => unskipAt_spec hc₀ hc hneg
      refine ⟨unskipAt c₀ c, ipra_fact [sp] => sp.andE₁, ?_⟩
      change Foundations.GeneratedModels.FirstCover.Matches M x (orbitMissTest act K) (var 0) (ClassList.read skipRows _) c
      rw [hskip_at]
      refine (orbitMiss_iff act K _ c).mpr ⟨zero, ipra_fact [hK] => hK, ?_⟩
      have hinv := ipra_fact [sp] => sp.andE₂
      have hz := hzero c hc
      ipra_derive [hinv, hz]
      exact (congrInst3 act (.eqRefl zero) hinv (.eqRefl (var 0))).eqTrans hz
    refl := fun {v} ⟨hv, _⟩ =>
      (orbitMiss_iff act K v v).mpr ⟨zero, ipra_fact [hK] => hK, hzero v hv⟩
    symm := fun {v w} ⟨hv, _⟩ _ hvw => by
      obtain ⟨j, hj, heq⟩ := (orbitMiss_iff act K v w).mp hvw
      exact (orbitMiss_iff act K w v).mpr (hsymm_act j v w hv hj heq)
    trans := fun {v₁ v₂ v₃} ⟨hv₁, _⟩ _ _ h12 h23 => by
      obtain ⟨j₁, _, heq1⟩ := (orbitMiss_iff act K v₁ v₂).mp h12
      obtain ⟨j₂, _, heq2⟩ := (orbitMiss_iff act K v₂ v₃).mp h23
      have hr : lt (rem (j₂ + j₁) K) K ∈ theory M x :=
        ipra_fact [hK] => (div_mod_at (x := j₂ + j₁) (Common.pos_of_one_le hK)).andE₂
      have hm := hmod (j₂ + j₁) v₁ hv₁
      have ha := hadd j₂ j₁ v₁ hv₁
      exact (orbitMiss_iff act K v₁ v₃).mpr ⟨rem (j₂ + j₁) K, hr,
        ipra_fact [hm, ha, heq1, heq2] =>
          hm.eqSymm.eqTrans (ha.eqTrans ((congrInst3 act (.eqRefl j₂) heq1 (.eqRefl (var 0))).eqTrans heq2))⟩
  }
  let rectMap : PTm 3 :=
    unskipAt (inst1 c₀ (var 2)) (inst3 act (var 1) (inst2 C.rep (var 0) (var 2)) (var 2))
  have hrect_at (i j : PTm 1) :
      inst3 rectMap i j (var 0) = unskipAt c₀ (inst3 act j (ClassList.read C.rep i) (var 0)) := by
    change Syn.subst ![i, j, var 0] rectMap = _
    simp only [rectMap, unskipAt, ClassList.read, PTm.subst_monus,
      InductTactics.subst_one, subst_inst1, subst_inst2, subst_inst3, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, inst1_var]
  have hle1 : le (C.size * K) (pred u) ∈ theory M x := by
    refine rectangle_injection (M := C.size) (R := K) (N := pred u) rectMap ?_ ?_
    · intro i j hi _
      rw [hrect_at]
      have ⟨hc, hne⟩ := hP_act j _ (hcov.rep_valid hi)
      have hneg := Foundations.GeneratedModels.mem_neg_iff.mpr hne
      exact ipra_fact [hc₀, hc, hneg] => (unskipAt_spec hc₀ hc hneg).andE₁
    · intro i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ heq
      rw [hrect_at, hrect_at] at heq
      have h1 := hP_act j₁ _ (hcov.rep_valid hi₁)
      have h2 := hP_act j₂ _ (hcov.rep_valid hi₂)
      have hneg1 := Foundations.GeneratedModels.mem_neg_iff.mpr h1.2
      have hneg2 := Foundations.GeneratedModels.mem_neg_iff.mpr h2.2
      have sp1 := ipra_fact [hc₀, hc1 := h1.1, hneg1] => (unskipAt_spec hc₀ hc1 hneg1).andE₂
      have sp2 := ipra_fact [hc₀, hc2 := h2.1, hneg2] => (unskipAt_spec hc₀ hc2 hneg2).andE₂
      have hact_eq : (inst3 act j₁ (ClassList.read C.rep i₁) (var 0) ≐
          inst3 act j₂ (ClassList.read C.rep i₂) (var 0)) ∈ theory M x := by
        ipra_derive [heq, sp1, sp2]
        exact sp1.eqSymm.eqTrans
          ((congrAdd heq (congrMonus (.eqRefl one) (congrMonus (.eqRefl c₀) heq))).eqTrans sp2)
      have hr1 : C.Rel M x (ClassList.read C.rep i₁) (inst3 act j₂ (ClassList.read C.rep i₂) (var 0)) :=
        (orbitMiss_iff act K _ _).mpr ⟨j₁, hj₁, hact_eq⟩
      have hr2 : C.Rel M x (ClassList.read C.rep i₂) (inst3 act j₂ (ClassList.read C.rep i₂) (var 0)) :=
        (orbitMiss_iff act K _ _).mpr ⟨j₂, hj₂, of_derivation (M := M) (x := x) .nil (.eqRefl _)⟩
      have hi_eq := hcov.unique h2 hi₁ hi₂ hr1 hr2
      refine ⟨hi_eq, ?_⟩
      let v := ClassList.read C.rep i₁
      have hv : P v := hcov.rep_valid hi₁
      have hsame_v : (inst3 act j₁ v (var 0) ≐ inst3 act j₂ v (var 0)) ∈ theory M x := by
        ipra_derive [hact_eq, hi_eq]
        exact hact_eq.eqTrans (congrInst3 act (.eqRefl j₂)
          (by exact congrInst2 C.rep hi_eq.eqSymm (.eqRefl (var 0))) (.eqRefl (var 0)))
      have no_lt : ∀ a b, lt a K ∈ theory M x → lt b K ∈ theory M x →
          lt a b ∈ theory M x → (inst3 act a v (var 0) ≐ inst3 act b v (var 0)) ∈ theory M x →
          False := by
        intro a b ha hb hab heab
        let d := monus b a
        have hd1 : le one d ∈ theory M x := by
          ipra_derive [hab]
          have h2 : _ ⊢[PRAAx] b ≐ succ a + monus b (succ a) := eq_add_of_le hab
          have hs : _ ⊢[PRAAx] b ≐ a + succ (monus b (succ a)) := h2.eqTrans (by ipra_ring)
          have h3 : _ ⊢[PRAAx] d ≐ succ (monus b (succ a)) :=
            (congrMonus hs (.eqRefl a)).eqTrans (add_monus' (succ (monus b (succ a))) a)
          exact le_congr (.eqRefl one) h3.eqSymm (by ipra_le!)
        have hdK : lt d K ∈ theory M x := by
          ipra_derive [hab, hb]
          exact lt_of_le_of_lt (Common.monus_le_self b a) hb
        have hsum_ab : (d + a ≐ b) ∈ theory M x :=
          ipra_fact [hab] => (add_comm d a).eqTrans (eq_add_of_le (le_of_lt hab)).eqSymm
        have hsum_Ka : (monus K a + a ≐ K) ∈ theory M x :=
          ipra_fact [ha] => (add_comm (monus K a) a).eqTrans (eq_add_of_le (le_of_lt ha)).eqSymm
        have ha1 := hadd (monus K a) a v hv.1
        have ha2 := hadd (monus K a) b v hv.1
        have ha3 := hadd K d v hv.1
        have hp1 := hper v hv.1
        have hp2 := hper (inst3 act d v (var 0)) (hinto d v hv.1)
        have hfix : (inst3 act d v (var 0) ≐ v) ∈ theory M x := by
          ipra_derive [heab, hsum_ab, hsum_Ka, ha1, ha2, ha3, hp1, hp2]
          have hL : _ ⊢[PRAAx] inst3 act (monus K a) (inst3 act a v (var 0)) (var 0) ≐ v :=
            ha1.eqSymm.eqTrans ((congrInst3 act hsum_Ka (.eqRefl v) (.eqRefl (var 0))).eqTrans hp1)
          have hR : _ ⊢[PRAAx] inst3 act (monus K a) (inst3 act b v (var 0)) (var 0) ≐
              inst3 act d v (var 0) :=
            ha2.eqSymm.eqTrans ((congrInst3 act
              ((congrAdd (.eqRefl (monus K a)) hsum_ab.eqSymm).eqTrans ((congrAdd (.eqRefl (monus K a)) (add_comm d a)).eqTrans ((add_assoc (monus K a) a d).eqSymm.eqTrans (congrAdd hsum_Ka (.eqRefl d)))))
              (.eqRefl v) (.eqRefl (var 0))).eqTrans (ha3.eqTrans hp2))
          exact hR.eqSymm.eqTrans
            ((congrInst3 act (.eqRefl (monus K a)) heab.eqSymm (.eqRefl (var 0))).eqTrans hL)
        exact hfree v d hv.1 hv.2 hd1 hdK hfix
      rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_le j₁ j₂)) with h12 | h21
      · exact False.elim (no_lt j₁ j₂ hj₁ hj₂ h12 hsame_v)
      · rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_le j₂ j₁)) with h21' | h12'
        · exact False.elim (no_lt j₂ j₁ hj₂ hj₁ h21' (ipra_fact [hsame_v] => hsame_v.eqSymm))
        · exact ipra_fact [h12', h21] => le_antisymm h12' h21
  have hle2 : le (pred u) (C.size * K) ∈ theory M x := by
    refine rectangle_surjection (M := C.size) (R := K) (N := pred u) rectMap ?_
    intro w hw
    have sp := ipra_fact [hc₀, hw] => skipAt_spec hc₀ hw
    let c := skipAt c₀ w
    have hc : P c := ⟨ipra_fact [sp] => sp.andE₁,
      Foundations.GeneratedModels.mem_neg_iff.mp (ipra_fact [sp] => sp.andE₂.andE₁)⟩
    obtain ⟨i, hi, hrel⟩ := hcov.covers hc
    obtain ⟨j, hj, heq⟩ := (orbitMiss_iff act K _ c).mp hrel
    refine ⟨i, j, hi, hj, ?_⟩
    rw [hrect_at]
    have hinv := ipra_fact [sp] => sp.andE₂.andE₂
    ipra_derive [heq, hinv]
    exact (congrMonus heq (congrMonus (.eqRefl one) (congrMonus (.eqRefl c₀) heq))).eqTrans hinv
  have hpu_eq : (pred u ≐ K * C.size) ∈ theory M x :=
    ipra_fact [hle1, hle2] => (le_antisymm hle2 hle1).eqTrans (mul_comm C.size K)
  ipra_derive [hu, hpu_eq]
  have hu_eq : _ ⊢[PRAAx] u ≐ one + K * C.size :=
    (Common.pos_of_one_le hu).eqTrans ((congrSucc hpu_eq).eqTrans (by ipra_ring))
  exact (congrAp2 remF hu_eq (.eqRefl K)).eqTrans (Division.rem_add_mul one K C.size)

end FreeCyclicOrbitDivisibility

-- ============================================================================
-- Section 3: Commuting matrix weight congruence mod K
-- ============================================================================

section CommutingMatrixWeightCongruence

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Canonical integral representative column for coset label `c < weight A d`
modulo `A ℤ^d`. -/
def cosetDecode (A d c : PTm n) : PTm n :=
  readRect (weight A d) d one
    (boundedPreimage key (pw (weight A d) d) (pairT A d) (c * width A d))

ipra_subst cosetDecode [subst_readRect, subst_weight, subst_boundedPreimage,
  RationalCosetCode.subst_width]

/-- `cosetDecode A d c` is always an integral column. -/
theorem cosetDecode_integer (A d c : PTm n) :
    Γ ⊢[PRAAx] integerRect (cosetDecode A d c) d one :=
  readRect_integer (weight A d) d one _

/-- `cosetDecode` is a right inverse to `RationalCosetCode.code A d` on `{0, ..., weight A d - 1}`. -/
theorem code_cosetDecode {A d c : PTm n}
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d))
    (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] lt c (weight A d)) :
    Γ ⊢[PRAAx] code A d (cosetDecode A d c) ≐ c := by
  have iam := ia
  have hw1 : Γ ⊢[PRAAx] le one (width A d) := pw_one_le nz (pred d)
  have hlt_prod : Γ ⊢[PRAAx] lt (c * width A d) (pw (weight A d) d) :=
    lt_congr (add_zero _) (width_size A hd) (pair_lt hc hw1)
  have hspec := bounded_preimage_spec key (pw (weight A d) d) (pairT A d) (c * width A d)
    (key_range iam nz hd) (key_distinct iam nz hd) hlt_prod
  let r := boundedPreimage key (pw (weight A d) d) (pairT A d) (c * width A d)
  have hkey_eq := (congrInst2 key (RationalCosetCode.read_back nz hspec.andE₁) (.eqRefl (pairT A d))).eqTrans
    hspec.andE₂
  have hq := RationalCosetCode.quotient_of_residue iam nz hd (cosetDecode_integer A d c)
  exact hq.eqSymm.eqTrans
    ((congrAp2 quoF (hkey_eq.eqTrans (add_zero (c * width A d)).eqSymm) (.eqRefl (width A d))).eqTrans
      (pair_fst (Common.pos_of_one_le hw1) hw1))

private theorem commutes_power_w104 {V M d : PTm n} (k : PTm n)
    (h : Γ ⊢[PRAAx] commutes V M d) :
    Γ ⊢[PRAAx] commutes (power V d k) M d := by
  ipra_binduct k using [RationalCyclicAction.subst_commutes, subst_power]
  · unfold RationalCyclicAction.commutes
    exact ipra_chain matEq_trans [
      matMul_congr_left M d d d (matEq_of_eq (power_zero V d)),
      matMul_id_left M d d,
      matEq_symm (RationalMatrixAlgebra.matMul_id_right M d d),
      matMul_congr_right M d d d (matEq_symm (matEq_of_eq (power_zero V d)))]
  · ipra_step [ih] with [h] using [RationalCyclicAction.subst_commutes, subst_power]
    ipra_scope i sh Δ
    unfold RationalCyclicAction.commutes at h ih ⊢
    exact ipra_chain matEq_trans [
      matMul_congr_left (sh M) (sh d) (sh d) (sh d) (matEq_of_eq (power_succ (sh V) (sh d) i)),
      matMul_assoc (sh V) (power (sh V) (sh d) i) (sh M) (sh d) (sh d) (sh d) (sh d),
      matMul_congr_right (sh V) (sh d) (sh d) (sh d) ih,
      matEq_symm (matMul_assoc (sh V) (sh M) (power (sh V) (sh d) i) (sh d) (sh d) (sh d) (sh d)),
      matMul_congr_left (power (sh V) (sh d) i) (sh d) (sh d) (sh d) h,
      matMul_assoc (sh M) (sh V) (power (sh V) (sh d) i) (sh d) (sh d) (sh d) (sh d),
      matMul_congr_right (sh M) (sh d) (sh d) (sh d)
        (matEq_symm (matEq_of_eq (power_succ (sh V) (sh d) i)))]

private theorem commutes_orbitSum_w104 {V M d : PTm n} (k : PTm n)
    (h : Γ ⊢[PRAAx] commutes V M d) :
    Γ ⊢[PRAAx] commutes (orbitSum V d k) M d := by
  ipra_binduct k using [RationalCyclicAction.subst_commutes, RationalCyclicAction.subst_orbitSum]
  · unfold RationalCyclicAction.commutes
    exact ipra_chain matEq_trans [
      matMul_congr_left M d d d (matEq_of_eq (orbit_zero V d)),
      RationalBlockTriangular.matMul_zero_left d d d M,
      matEq_symm (matMul_zero_right d d d M),
      matMul_congr_right M d d d (matEq_symm (matEq_of_eq (orbit_zero V d)))]
  · ipra_step [ih] with [h] using [RationalCyclicAction.subst_commutes, RationalCyclicAction.subst_orbitSum]
    ipra_scope i sh Δ
    unfold RationalCyclicAction.commutes at ih ⊢
    have hp := commutes_power_w104 i h
    unfold RationalCyclicAction.commutes at hp
    exact ipra_chain matEq_trans [
      matMul_congr_left (sh M) (sh d) (sh d) (sh d) (matEq_of_eq (orbit_succ (sh V) (sh d) i)),
      RationalMatrixDistributivity.matMul_add_left (orbitSum (sh V) (sh d) i)
        (power (sh V) (sh d) i) (sh M) (sh d) (sh d) (sh d),
      matAdd_congr_matEq ih hp,
      matEq_symm (matMul_add_right (sh M) (orbitSum (sh V) (sh d) i)
        (power (sh V) (sh d) i) (sh d) (sh d) (sh d)),
      matMul_congr_right (sh M) (sh d) (sh d) (sh d)
        (matEq_symm (matEq_of_eq (orbit_succ (sh V) (sh d) i)))]

private theorem commutes_primitive_w104 {V M d : PTm n} (k : PTm n)
    (h : Γ ⊢[PRAAx] commutes V M d) :
    Γ ⊢[PRAAx] commutes (primitive V d k) M d := by
  ipra_binduct k using [RationalCyclicAction.subst_commutes, RationalCyclicAction.subst_primitive]
  · unfold RationalCyclicAction.commutes
    exact ipra_chain matEq_trans [
      matMul_congr_left M d d d (matEq_of_eq (primitive_zero V d)),
      RationalBlockTriangular.matMul_zero_left d d d M,
      matEq_symm (matMul_zero_right d d d M),
      matMul_congr_right M d d d (matEq_symm (matEq_of_eq (primitive_zero V d)))]
  · ipra_step [ih] with [h] using [RationalCyclicAction.subst_commutes, RationalCyclicAction.subst_primitive]
    ipra_scope i sh Δ
    unfold RationalCyclicAction.commutes at ih ⊢
    have ho := commutes_orbitSum_w104 i h
    unfold RationalCyclicAction.commutes at ho
    exact ipra_chain matEq_trans [
      matMul_congr_left (sh M) (sh d) (sh d) (sh d) (matEq_of_eq (primitive_succ (sh V) (sh d) i)),
      RationalMatrixDistributivity.matMul_add_left (primitive (sh V) (sh d) i)
        (orbitSum (sh V) (sh d) i) (sh M) (sh d) (sh d) (sh d),
      matAdd_congr_matEq ih ho,
      matEq_symm (matMul_add_right (sh M) (primitive (sh V) (sh d) i)
        (orbitSum (sh V) (sh d) i) (sh d) (sh d) (sh d)),
      matMul_congr_right (sh M) (sh d) (sh d) (sh d)
        (matEq_symm (matEq_of_eq (primitive_succ (sh V) (sh d) i)))]

private theorem commutes_cycleDerivativeInverse {V M d : PTm n} (K : PTm n)
    (h : Γ ⊢[PRAAx] commutes V M d) :
    Γ ⊢[PRAAx] commutes (cycleDerivativeInverse V d K) M d := by
  have hp := commutes_primitive_w104 K h
  unfold RationalCyclicAction.commutes at hp ⊢
  unfold cycleDerivativeInverse
  exact ipra_chain matEq_trans [
    RationalMatrixDistributivity.matMul_neg_left (primitive V d K) M d d d,
    matNeg_congr_matEq hp,
    matEq_symm (matMul_neg_right M (primitive V d K) d d d)]

private theorem derivativeInverse_mul_sub_of_period_free {U d K j : PTm n}
    (hU_per : Γ ⊢[PRAAx] matEq (power U d K) (identityMat d) d d)
    (hU_free : Γ ⊢[PRAAx] freePowers U d K)
    (hj1 : Γ ⊢[PRAAx] le one j) (hjK : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] matEq
      (matMul (cycleDerivativeInverse (power U d j) d K)
        (matSub (power U d j) (identityMat d) d d) d d d)
      (scaleMat (natCode K) (identityMat d) d d) d d := by
  let V := power U d j
  let A := matSub V (identityMat d) d d
  have hV_per : Γ ⊢[PRAAx] matEq (power V d K) (identityMat d) d d := by
    have h1 := power_mul (Γ := Γ) U d j K
    have h2 : Γ ⊢[PRAAx] matEq (power U d (K * j)) (power U d (j * K)) d d := by
      ipra_rw [mul_comm K j] using [subst_matEq, subst_power]
      exact matEq_refl _ _ _
    have h3 := power_mul (Γ := Γ) U d K j
    exact ipra_chain matEq_trans [h1, h2, matEq_symm h3, power_of_matEq j hU_per, power_id_w104 d j]
  have hAS : Γ ⊢[PRAAx] matEq (matMul A (orbitSum V d K) d d d) (zeroMat d d) d d :=
    matEq_trans (sub_mul_orbitSum V d K)
      (matEq_trans (matSub_congr_matEq hV_per (matEq_refl (identityMat d) d d))
        (matSub_self (identityMat d) d d))
  have hnz : Γ ⊢[PRAAx] nonzero (determinant A d) := freePowers_at hU_free hj1 hjK
  have hS0 : Γ ⊢[PRAAx] matEq (orbitSum V d K) (zeroMat d d) d d :=
    ipra_chain matEq_trans [
      matEq_symm (matMul_id_left (orbitSum V d K) d d),
      matMul_congr_left (orbitSum V d K) d d d
        (matEq_symm (RationalPositiveDefiniteInverse.ratInv_mul_left A d hnz)),
      matMul_assoc (RationalPositiveDefiniteInverse.ratInv A d) A (orbitSum V d K) d d d d,
      matMul_congr_right (RationalPositiveDefiniteInverse.ratInv A d) d d d hAS,
      matMul_zero_right d d d (RationalPositiveDefiniteInverse.ratInv A d)]
  have hneg : Γ ⊢[PRAAx] matEq (matSub (identityMat d) V d d) (matNeg A d d) d d := by
    exact RationalMatrixTraceAndProjectors.matAdd_cancel_right (ipra_chain matEq_trans [
      matAdd_comm (matSub (identityMat d) V d d) A d d,
      matAdd_assoc V (matNeg (identityMat d) d d) (matSub (identityMat d) V d d) d d,
      matAdd_congr_matEq (matEq_refl V d d) (ipra_chain matEq_trans [
        matEq_symm (matAdd_assoc (matNeg (identityMat d) d d) (identityMat d) (matNeg V d d) d d),
        matAdd_congr_matEq (matEq_trans (matAdd_comm _ _ d d) (matAdd_neg_cancel _ d d))
          (matEq_refl _ d d),
        matAdd_zero_left _ d d]),
      matAdd_neg_cancel V d d,
      matEq_symm (matAdd_neg_cancel A d d),
      matAdd_comm A (matNeg A d d) d d])
  have hcomm_VA : Γ ⊢[PRAAx] commutes V A d := by
    unfold RationalCyclicAction.commutes
    exact ipra_chain matEq_trans [
      matMul_sub_right V V (identityMat d) d d d,
      matSub_congr_matEq (matEq_refl _ d d)
        (matEq_trans (RationalMatrixAlgebra.matMul_id_right V d d)
          (matEq_symm (matMul_id_left V d d))),
      matEq_symm (matMul_sub_left V (identityMat d) V d d d)]
  have hcomm_RA := commutes_cycleDerivativeInverse K hcomm_VA
  have hRA : Γ ⊢[PRAAx] matEq (matMul A (cycleDerivativeInverse V d K) d d d)
      (scaleMat (natCode K) (identityMat d) d d) d d :=
    ipra_chain matEq_trans [
      matMul_neg_right A (primitive V d K) d d d,
      matEq_symm (RationalMatrixDistributivity.matMul_neg_left A (primitive V d K) d d d),
      matMul_congr_left (primitive V d K) d d d (matEq_symm hneg),
      matEq_symm (matAdd_zero_left _ d d),
      matAdd_congr_matEq (matEq_symm hS0) (matEq_refl _ d d),
      orbitSum_add_sub_primitive V d K]
  exact matEq_trans hcomm_RA hRA

private theorem lattice_mem_of_coprime_scales {A d K X Y : PTm n}
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d))
    (hd : Γ ⊢[PRAAx] le one d)
    (iX : Γ ⊢[PRAAx] integerRect X d one)
    (iY : Γ ⊢[PRAAx] integerRect Y d one)
    (hcop : Γ ⊢[PRAAx] gcd K (weight A d) ≐ one)
    (hK_eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode K) X d one) (matMul A Y d d one) d one) :
    Γ ⊢[PRAAx] code A d X ≐ code A d (zeroMat d one) := by
  let u := weight A d
  let Z₂ := matMul (adj A d) X d d one
  have iZ₂ : Γ ⊢[PRAAx] integerRect Z₂ d one :=
    integer_mul (RationalIntegralAdjugate.integral ia nz) iX
  have hu_eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode u) X d one) (matMul A Z₂ d d one) d one :=
    matEq_trans
      (matEq_symm (scaleMat_congr_matEq (rationalEq_refl (natCode u)) (matMul_id_left X d one)))
      (matEq_trans
        (matEq_symm (scaleMat_mul_right (natCode u) (identityMat d) X d d one))
        (matEq_trans
          (matMul_congr_left X d d one (matEq_symm (RationalIntegralAdjugate.right ia nz)))
          (matMul_assoc A (adj A d) X d d d one)))
  have branch {Δ : List (Fm PTm n)} {a b s t : PTm n} {W₁ W₂ : PTm n}
      (iA' : Δ ⊢[PRAAx] integerRect A d d) (nz' : Δ ⊢[PRAAx] le one (weight A d))
      (hd' : Δ ⊢[PRAAx] le one d) (iX' : Δ ⊢[PRAAx] integerRect X d one)
      (iW₁ : Δ ⊢[PRAAx] integerRect W₁ d one) (iW₂ : Δ ⊢[PRAAx] integerRect W₂ d one)
      (hb : Δ ⊢[PRAAx] one + t * b ≐ s * a)
      (h1 : Δ ⊢[PRAAx] matEq (scaleMat (natCode a) X d one) (matMul A W₁ d d one) d one)
      (h2 : Δ ⊢[PRAAx] matEq (scaleMat (natCode b) X d one) (matMul A W₂ d d one) d one) :
      Δ ⊢[PRAAx] code A d X ≐ code A d (zeroMat d one) := by
    let W₀ := matSub (scaleMat (natCode s) W₁ d one) (scaleMat (natCode t) W₂ d one) d one
    have iW₀ : Δ ⊢[PRAAx] integerRect W₀ d one :=
      integer_add (integer_scale s iW₁) (integer_neg (integer_scale t iW₂))
    have hsum : Δ ⊢[PRAAx] matEq
        (matAdd X (scaleMat (natCode (t * b)) X d one) d one)
        (scaleMat (natCode (s * a)) X d one) d one :=
      ipra_chain matEq_trans [
        matAdd_congr_matEq (matEq_symm (RationalMatrixScaling.scaleMat_one X d one))
          (matEq_refl _ d one),
        nat_scale_add one (t * b) X d one,
        nat_scale_congr X d one hb]
    have hsubX : Δ ⊢[PRAAx] matEq X
        (matSub (scaleMat (natCode (s * a)) X d one)
          (scaleMat (natCode (t * b)) X d one) d one) d one :=
      RationalMatrixTraceAndProjectors.matAdd_cancel_right (ipra_chain matEq_trans [
        hsum,
        matEq_symm (ipra_chain matEq_trans [
          matAdd_assoc _ (matNeg _ d one) _ d one,
          matAdd_congr_matEq (matEq_refl _ d one)
            (matEq_trans (matAdd_comm _ _ d one) (matAdd_neg_cancel _ d one)),
          RationalBlockTriangular.matAdd_zero_right _ d one])])
    have hX_AW : Δ ⊢[PRAAx] matEq X (matMul A W₀ d d one) d one :=
      ipra_chain matEq_trans [
        hsubX,
        matSub_congr_matEq
          (ipra_chain matEq_trans [
            matEq_symm (nat_scale_mul s a X d one),
            scaleMat_congr_matEq (rationalEq_refl _) h1,
            matEq_symm (scaleMat_mul_left (natCode s) A W₁ d d one)])
          (ipra_chain matEq_trans [
            matEq_symm (nat_scale_mul t b X d one),
            scaleMat_congr_matEq (rationalEq_refl _) h2,
            matEq_symm (scaleMat_mul_left (natCode t) A W₂ d d one)]),
        matEq_symm (matMul_sub_right A _ _ d d one)]
    exact code_zero_of_product (iA') nz' hd' iX' iW₀ hX_AW
  refine .orE (bezout_at K u) ?_ ?_
  · have hb : _ ⊢[PRAAx] one + Bezout.cur zero one (succ u) K u * u ≐
        Bezout.cur one zero (succ u) K u * K :=
      (congrAdd hcop.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0
    exact branch ia.wk nz.wk hd.wk iX.wk iY.wk iZ₂.wk hb hK_eq.wk hu_eq.wk
  · have hb : _ ⊢[PRAAx] one + Bezout.cur one zero (succ u) K u * K ≐
        Bezout.cur zero one (succ u) K u * u :=
      (congrAdd hcop.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0
    exact branch ia.wk nz.wk hd.wk iX.wk iZ₂.wk iY.wk hb hu_eq.wk hK_eq.wk

/-- For any nonsingular integral matrix `A` commuting with an integral period-`K`
free-power matrix `U`, `gcd K (weight A d) ≐ one` forces
`rem (weight A d) K ≐ rem one K`. -/
theorem commuting_cycle_weight_rem_eq_one {M : PRAModel} {x : M.V}
    {U A d K : PTm 1}
    (hd : le one d ∈ theory M x)
    (hK : le one K ∈ theory M x)
    (iU : integerRect U d d ∈ theory M x)
    (iA : integerRect A d d ∈ theory M x)
    (hcomm : commutes U A d ∈ theory M x)
    (hU_per : matEq (power U d K) (identityMat d) d d ∈ theory M x)
    (hU_free : freePowers U d K ∈ theory M x)
    (hcop : (gcd K (weight A d) ≐ one) ∈ theory M x) :
    (rem (weight A d) K ≐ rem one K) ∈ theory M x := by
  let u := weight A d
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (zero_or_succ u)) with hz0 | hs0
  · ipra_derive [hcop, hz0]
    have hK1 : _ ⊢[PRAAx] K ≐ one :=
      (Gcd.gcd_zero_right K).eqSymm.eqTrans
        ((Gcd.congrGcd (.eqRefl K) hz0.eqSymm).eqTrans hcop)
    have rem_mod_one (t : PTm 1) : [gcd K (weight A d) ≐ one, u ≐ zero] ⊢[PRAAx] rem t one ≐ zero :=
      dvd_of_multiple (one_mul t).eqSymm
    exact (congrAp2 remF hz0 hK1).eqTrans
      ((rem_mod_one zero).eqTrans ((rem_mod_one one).eqSymm.eqTrans (congrAp2 remF (.eqRefl one) hK1.eqSymm)))
  · have nz : le one u ∈ theory M x :=
      ipra_fact [hs0] => le_congr (.eqRefl one) hs0.eqSymm (by ipra_le!)
    have iam : RationalDeterminantPrimeIntegral.integerMatrix A d ∈ theory M x :=
      ipra_fact [iA] => iA
    let c₀ := code A d (zeroMat d one)
    have hc₀ : lt c₀ u ∈ theory M x :=
      ipra_fact [iam, nz] => RationalCosetCode.code_lt iam nz (integer_zero d one)
    let act : PTm 3 :=
      code (inst1 A (var 2)) (inst1 d (var 2))
        (matMul (power (inst1 U (var 2)) (inst1 d (var 2)) (var 0))
          (cosetDecode (inst1 A (var 2)) (inst1 d (var 2)) (var 1))
          (inst1 d (var 2)) (inst1 d (var 2)) one)
    have hact_at (j c : PTm 1) :
        inst3 act j c (var 0) = code A d (matMul (power U d j) (cosetDecode A d c) d d one) := by
      change Syn.subst ![j, c, var 0] act = _
      simp only [act, subst_code, subst_matMul, subst_power, subst_cosetDecode, subst_inst1,
        Syn.subst_var, InductTactics.subst_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, inst1_var]
    have hmul_code (j X Y : PTm 1)
        (iX : integerRect X d one ∈ theory M x) (iY : integerRect Y d one ∈ theory M x)
        (heq : (code A d X ≐ code A d Y) ∈ theory M x) :
        (code A d (matMul (power U d j) X d d one) ≐
         code A d (matMul (power U d j) Y d d one)) ∈ theory M x := by
      ipra_derive [iU, iA, nz, hd, hcomm, iX, iY, heq]
      have iam' := iA
      have hc := RationalCosetCode.collision iam' nz iX iY heq
      have iUj := integer_power j iU
      have hcp := commutes_power_w104 j hcomm
      unfold RationalCyclicAction.commutes at hcp
      have hdiff : _ ⊢[PRAAx] matEq
          (matSub (matMul (power U d j) X d d one) (matMul (power U d j) Y d d one) d one)
          (matMul A (matMul (power U d j) (RationalCosetCode.witness A d X Y) d d one) d d one)
          d one :=
        ipra_chain matEq_trans [
          matEq_symm (matMul_sub_right (power U d j) X Y d d one),
          matMul_congr_right (power U d j) d d one hc.andE₂,
          matEq_symm (matMul_assoc (power U d j) A _ d d d one),
          matMul_congr_left _ d d one hcp,
          matMul_assoc A (power U d j) _ d d d one]
      exact RationalCosetCode.code_eq_of_difference iam' nz hd
        (integer_mul iUj iX) (integer_mul iUj iY) (integer_mul iUj hc.andE₁) hdiff
    refine free_cyclic_action_rem_eq_one act nz hK hc₀ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j c _
      rw [hact_at]
      ipra_derive [iam, nz, iU]
      exact RationalCosetCode.code_lt iam nz (integer_mul (integer_power j iU) (cosetDecode_integer A d c))
    · intro c hc
      rw [hact_at]
      ipra_derive [iU, iA, nz, hd, hc]
      have iam' := iA
      have heq := RationalCosetCode.code_eq_of_difference iam' nz hd
        (integer_mul (integer_power zero iU) (cosetDecode_integer A d c))
        (cosetDecode_integer A d c) (integer_zero d one)
        (ipra_chain matEq_trans [
          matSub_congr_matEq
            (matEq_trans (matMul_congr_left _ d d one (matEq_of_eq (power_zero U d)))
              (matMul_id_left _ d one))
            (matEq_refl _ d one),
          matSub_self _ d one,
          matEq_symm (matMul_zero_right d d one A)])
      exact heq.eqTrans (code_cosetDecode iA nz hd hc)
    · intro i j c hc
      rw [hact_at, hact_at, hact_at]
      have i1 : integerRect (matMul (power U d j) (cosetDecode A d c) d d one) d one ∈ theory M x :=
        ipra_fact [iU] => integer_mul (integer_power j iU) (cosetDecode_integer A d c)
      have i2 := of_derivation (M := M) (x := x) .nil (cosetDecode_integer A d (code A d (matMul (power U d j) (cosetDecode A d c) d d one)))
      have hcd : (code A d (matMul (power U d j) (cosetDecode A d c) d d one) ≐
          code A d (cosetDecode A d (code A d (matMul (power U d j) (cosetDecode A d c) d d one)))) ∈ theory M x := by
        have hlt := ipra_fact [iam, nz, i1] => RationalCosetCode.code_lt iam nz i1
        exact ipra_fact [iA, nz, hd, hlt] => (code_cosetDecode iA nz hd hlt).eqSymm
      have hstep := hmul_code i _ _ i1 i2 hcd
      have hpow : (code A d (matMul (power U d (i + j)) (cosetDecode A d c) d d one) ≐
          code A d (matMul (power U d i) (matMul (power U d j) (cosetDecode A d c) d d one) d d one)) ∈ theory M x := by
        ipra_derive [iU, iA, nz, hd]
        exact RationalCosetCode.code_eq_of_difference (iA) nz hd
          (integer_mul (integer_power (i + j) iU) (cosetDecode_integer A d c))
          (integer_mul (integer_power i iU) (integer_mul (integer_power j iU) (cosetDecode_integer A d c)))
          (integer_zero d one)
          (ipra_chain matEq_trans [
            matSub_congr_matEq
              (matEq_trans (matMul_congr_left _ d d one (RationalCyclicAction.power_add U d i j))
                (matMul_assoc (power U d i) (power U d j) _ d d d one))
              (matEq_refl _ d one),
            matSub_self _ d one,
            matEq_symm (matMul_zero_right d d one A)])
      exact ipra_fact [hpow, hstep] => hpow.eqTrans hstep
    · intro c hc
      rw [hact_at]
      ipra_derive [iU, iA, nz, hd, hU_per, hc]
      have iam' := iA
      have heq := RationalCosetCode.code_eq_of_difference iam' nz hd
        (integer_mul (integer_power K iU) (cosetDecode_integer A d c))
        (cosetDecode_integer A d c) (integer_zero d one)
        (ipra_chain matEq_trans [
          matSub_congr_matEq
            (matEq_trans (matMul_congr_left _ d d one hU_per) (matMul_id_left _ d one))
            (matEq_refl _ d one),
          matSub_self _ d one,
          matEq_symm (matMul_zero_right d d one A)])
      exact heq.eqTrans (code_cosetDecode iA nz hd hc)
    · intro j
      rw [hact_at]
      have h0 : (code A d (cosetDecode A d c₀) ≐ code A d (zeroMat d one)) ∈ theory M x :=
        ipra_fact [iA, nz, hd, hc₀] => code_cosetDecode iA nz hd hc₀
      have hst := hmul_code j (cosetDecode A d c₀) (zeroMat d one)
        (of_derivation (M := M) (x := x) .nil (cosetDecode_integer A d c₀))
        (of_derivation (M := M) (x := x) .nil (integer_zero d one)) h0
      have hz := ipra_fact [iU, iA, nz, hd] =>
        RationalCosetCode.code_eq_of_difference (iA) nz hd
          (integer_mul (integer_power j iU) (integer_zero d one))
          (integer_zero d one) (integer_zero d one)
          (ipra_chain matEq_trans [
            matSub_congr_matEq (matMul_zero_right d d one (power U d j)) (matEq_refl _ d one),
            matSub_self _ d one,
            matEq_symm (matMul_zero_right d d one A)])
      exact ipra_fact [hst, hz] => hst.eqTrans hz
    · intro c j hc hne hj1 hjK hfix
      rw [hact_at] at hfix
      apply hne
      let X := cosetDecode A d c
      have hX_eq : (code A d X ≐ c) ∈ theory M x :=
        ipra_fact [iA, nz, hd, hc] => code_cosetDecode iA nz hd hc
      have hcoll : (code A d (matMul (power U d j) X d d one) ≐ code A d X) ∈ theory M x :=
        ipra_fact [hfix, hX_eq] => hfix.eqTrans hX_eq.eqSymm
      have hmem : (code A d X ≐ code A d (zeroMat d one)) ∈ theory M x := by
        have iX0 : integerRect X d one ∈ theory M x :=
          of_derivation (M := M) (x := x) .nil (cosetDecode_integer A d c)
        ipra_derive [iU, iA, nz, hd, hcomm, hU_per, hU_free, hcop, hj1, hjK, hcoll, iX0]
        have iam' := iA
        have iX := iX0
        have iUj := integer_power j iU
        have hc' := RationalCosetCode.collision iam' nz (integer_mul iUj iX) iX hcoll
        let D := matSub (power U d j) (identityMat d) d d
        let R := cycleDerivativeInverse (power U d j) d K
        have iR : _ ⊢[PRAAx] integerRect R d d := cycleDerivativeInverse_integer K iUj
        have hRD := derivativeInverse_mul_sub_of_period_free hU_per hU_free hj1 hjK
        let W := RationalCosetCode.witness A d (matMul (power U d j) X d d one) X
        have hcomm_RA : _ ⊢[PRAAx] matEq (matMul R A d d d) (matMul A R d d d) d d :=
          commutes_cycleDerivativeInverse K (commutes_power_w104 j hcomm)
        have hDX : _ ⊢[PRAAx] matEq (matMul D X d d one) (matMul A W d d one) d one :=
          matEq_trans (matMul_sub_left (power U d j) (identityMat d) X d d one)
            (matEq_trans (matSub_congr_matEq (matEq_refl _ d one) (matMul_id_left X d one))
              hc'.andE₂)
        have hKX : _ ⊢[PRAAx] matEq (scaleMat (natCode K) X d one)
            (matMul A (matMul R W d d one) d d one) d one :=
          matEq_trans (matEq_symm (scaleMat_congr_matEq (rationalEq_refl (natCode K)) (matMul_id_left X d one)))
            (matEq_trans (matEq_symm (scaleMat_mul_right (natCode K) (identityMat d) X d d one))
              (matEq_trans (matMul_congr_left X d d one (matEq_symm hRD))
                (matEq_trans (matMul_assoc R D X d d d one)
                  (matEq_trans (matMul_congr_right R d d one hDX)
                    (matEq_trans (matEq_symm (matMul_assoc R A W d d d one))
                      (matEq_trans (matMul_congr_left W d d one hcomm_RA)
                        (matMul_assoc A R W d d d one)))))))
        exact lattice_mem_of_coprime_scales iA nz hd iX
          (integer_mul iR hc'.andE₁) hcop hKX
      exact ipra_fact [hX_eq, hmem] => hX_eq.eqSymm.eqTrans hmem

end CommutingMatrixWeightCongruence

-- ============================================================================
-- Section 4: Principal norm NormTag & t-free Conductor upgrades
-- ============================================================================

section PrincipalNormTagAndConductorOrbitLocking

/-- Unconditional principal norm law `rem u r ≐ rem one r` on `p.enlarged` for
every divisor `r ∣ K` (`1 ≤ r`) and every `ElementNorm` with `gcd r u ≐ one`,
from any `integralCycle p.E p.e U p.d K`. Zero coprimality restriction on `p.denom`. -/
theorem integralCycle_enlarged_principal_norm_rem_eq_one {M : PRAModel} {x : M.V}
    (p : OrderProgram) {U K r u : PTm 1}
    (ordP : orderData p.E p.e p.d p.D ∈ theory M x)
    (hK : le one K ∈ theory M x)
    (hr1 : le one r ∈ theory M x)
    (hrK : dvd r K ∈ theory M x)
    (hcyc : integralCycle p.E p.e U p.d K ∈ theory M x)
    (hcop : (gcd r u ≐ one) ∈ theory M x)
    (hn : ElementNorm M x p.enlarged.E p.d u) :
    (rem u r ≐ rem one r) ∈ theory M x := by
  have hsub : integralCycle p.E p.e (power U p.d (quo K r)) p.d r ∈ theory M x :=
    ipra_fact [ordP, hK, hr1, hrK, hcyc] =>
      integralCycle_subcycle ordP.andE₁.andE₁.andE₁ hK hr1 hrK hcyc
  let U' := enlargedCycleAction p (power U p.d (quo K r))
  have hcycE : integralCycle p.enlarged.E p.enlarged.e U' p.d r ∈ theory M x :=
    ipra_fact [ordP, hsub] => OrderProgram.enlarged_integralCycle p ordP hsub
  obtain ⟨Z, iZ, hu_eq⟩ := hn
  let A := regRep p.enlarged.E p.d Z
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x :=
    ipra_fact [ordP] => OrderProgram.enlarged_data (p := p) ordP
  have iA : integerRect A p.d p.d ∈ theory M x :=
    ipra_fact [ordE, iZ] => integer_regular ordE.andE₂.andE₁ iZ
  have hcomm : commutes U' A p.d ∈ theory M x := by
    ipra_derive [ordE]
    let v := embedOver p (algCoords (power U p.d (quo K r)) p.e p.d)
    have halg := ordE.andE₁.andE₁
    unfold RationalCyclicAction.commutes
    exact ipra_chain matEq_trans [
      matEq_symm (regRep_algMul p.enlarged.E p.enlarged.e p.d v Z halg.andE₁),
      regRep_congr_matEq (algMul_comm halg v Z),
      regRep_algMul p.enlarged.E p.enlarged.e p.d Z v halg.andE₁]
  have hcop_w : (gcd r (weight A p.d) ≐ one) ∈ theory M x :=
    ipra_fact [hcop, hu_eq] => (Gcd.congrGcd (.eqRefl r) hu_eq.eqSymm).eqTrans hcop
  have hrem_w := commuting_cycle_weight_rem_eq_one
    (ipra_fact [ordE] => ordE.andE₂.andE₂.andE₂.andE₂)
    hr1
    (ipra_fact [hcycE] => hcycE.andE₂.andE₁)
    iA hcomm
    (ipra_fact [hcycE] => hcycE.andE₂.andE₂.andE₁)
    (ipra_fact [hcycE] => hcycE.andE₂.andE₂.andE₂)
    hcop_w
  exact ipra_fact [hrem_w, hu_eq] => (congrAp2 remF hu_eq (.eqRefl r)).eqTrans hrem_w

/-- Unconditional `NormTag M x p.enlarged.E p.enlarged.d r (modResidueTag r)` for
every divisor `r ∣ K` (`1 ≤ r`) from any `integralCycle p.E p.e U p.d K`. -/
theorem integralCycle_enlarged_modResidueTag_normTag {M : PRAModel} {x : M.V}
    (p : OrderProgram) {U K r : PTm 1}
    (ordP : orderData p.E p.e p.d p.D ∈ theory M x)
    (hK : le one K ∈ theory M x)
    (hr1 : le one r ∈ theory M x)
    (hrK : dvd r K ∈ theory M x)
    (hcyc : integralCycle p.E p.e U p.d K ∈ theory M x) :
    NormTag M x p.enlarged.E p.enlarged.d r (modResidueTag r) :=
  modResidueTag_normTag hr1 fun hcop hn =>
    integralCycle_enlarged_principal_norm_rem_eq_one p ordP hK hr1 hrK hcyc hcop hn

/-- Unconditional `NormTag` for `modResidueTag r` on `(cyclotomicOrder L).enlarged`
for every `Conductor M x L` and every divisor `r ∣ L` (`1 ≤ r`). -/
theorem Conductor.cyclotomicOrder_modResidueTag_normTag {M : PRAModel} {x : M.V} {L r : PTm 1}
    (c : Conductor M x L)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x) :
    NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r (modResidueTag r) := by
  have hL : le one L ∈ theory M x :=
    ipra_fact [h2 := c.two_le] => le_trans Common.one_le_two h2
  have ord_q := c.cyclotomic_order
  have cyc := c.primitive_cycle (of_derivation .nil (dvd_refl L))
  exact integralCycle_enlarged_modResidueTag_normTag (cyclotomicOrder L) ord_q hL hr1 hrL cyc

/-- `htag_one`-free AND `t`-free `EulerProjection` at `F₀ := modResidueTag r`
(`1 ≤ r`, `r ∣ L`) with cutoff `B₀ := L`. -/
theorem Conductor.radicalOrder_eulerProjection_modResidue
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig k_q r : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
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
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (hr : dvd r k_q ∈ theory M x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    q.EulerProjection p M x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) L N :=
  c.radicalOrder_eulerProjection_modResidueTag_at_L hL3 hdvd hN fldΩ hr_a hA_int hA_det hφ hω
    hresp hSig_unit hSig_ζ hSig_ω_pow pres_q hr1 hrL
    (c.cyclotomicOrder_modResidueTag_normTag hr1 hrL) hr

/-- Fully presentation-free, `t`-free, and `htag_one`-free `EulerProjection` at
`F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`), `B₀ := L`, and canonical modulus
`k_q := r * classDenominator (phi L) (cyclotomicOrder L).enlarged.D`. -/
theorem Conductor.radicalOrder_eulerProjection_modResidue_canonical
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig r : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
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
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    q.EulerProjection p M x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) L N := by
  have ord_q := c.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := cyclotomicOrder L) ord_q
  have pres_q := OrderProgram.enlarged_presentations_at (p := cyclotomicOrder L) ord_q
    (class_modulus_mul ord_qe hr1)
  have hr : dvd r (r * classDenominator (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D)
      ∈ theory M x := of_derivation .nil (dvd_of_multiple (.eqRefl _))
  exact c.radicalOrder_eulerProjection_modResidue hL3 hdvd hN fldΩ hr_a hA_int hA_det hφ hω
    hresp hSig_unit hSig_ζ hSig_ω_pow pres_q hr1 hrL hr

/-- `htag_one`-free AND `t`-free unimodular residue-tag orbit locking at `B₀ := L`. -/
theorem Conductor.radicalOrder_unimodular_orbit_locks_modResidue
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig k_q r a b : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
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
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (iinv : integerRect (kummerLagrangeInv (op L A)
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L))
      (N * phi L) one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (hr : dvd r k_q ∈ theory M x)
    (ha : (cyclotomicOrder L).enlarged.Active M x a)
    (hb : (cyclotomicOrder L).enlarged.Active M x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) :=
  c.radicalOrder_unimodular_orbit_locks_modResidueTag_at_L hL3 hdvd hN2 fldΩ hr_a hA_int hA_det
    hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow iinv pres_q hr1 hrL
    (c.cyclotomicOrder_modResidueTag_normTag hr1 hrL) hr ha hb

/-- Fully presentation-free, `t`-free, and `htag_one`-free unimodular residue-tag
orbit locking at `B₀ := L` and canonical `k_q := r * classDenominator ...`. -/
theorem Conductor.radicalOrder_unimodular_orbit_locks_modResidue_canonical
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig r a b : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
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
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (iinv : integerRect (kummerLagrangeInv (op L A)
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L))
      (N * phi L) one ∈ theory M x)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (ha : (cyclotomicOrder L).enlarged.Active M x a)
    (hb : (cyclotomicOrder L).enlarged.Active M x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  have ord_q := c.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := cyclotomicOrder L) ord_q
  have pres_q := OrderProgram.enlarged_presentations_at (p := cyclotomicOrder L) ord_q
    (class_modulus_mul ord_qe hr1)
  have hr : dvd r (r * classDenominator (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D)
      ∈ theory M x := of_derivation .nil (dvd_of_multiple (.eqRefl _))
  exact c.radicalOrder_unimodular_orbit_locks_modResidue hL3 hdvd hN2 fldΩ hr_a hA_int hA_det
    hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow iinv pres_q hr1 hrL hr ha hb

/-- `htag_one`-free AND `t`-free coprime-auxiliary residue-tag orbit locking at `B₀ := L`. -/
theorem Conductor.radicalOrder_coprime_orbit_locks_modResidue
    {M : PRAModel} {x : M.V}
    {N L A Ω aΩ r_a ζ ω Sig α₂ δ₂ q₂ k_q r a b : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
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
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (hq₂ : le one q₂ ∈ theory M x)
    (hcop : (gcd (kummerLagrangeScale (op L A)
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L)) q₂ ≐ one)
      ∈ theory M x)
    (iα₂ : integerRect α₂ (N * phi L) one ∈ theory M x)
    (iδ₂ : integerRect δ₂ (N * phi L) one ∈ theory M x)
    (hval₂ : let p := radicalOrder N L A
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e
          (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L))
          p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (hr : dvd r k_q ∈ theory M x)
    (ha : (cyclotomicOrder L).enlarged.Active M x a)
    (hb : (cyclotomicOrder L).enlarged.Active M x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) :=
  c.radicalOrder_coprime_orbit_locks_modResidueTag_at_L hL3 hdvd hN2 fldΩ hr_a hA_int hA_det
    hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow hq₂ hcop iα₂ iδ₂ hval₂ pres_q hr1 hrL
    (c.cyclotomicOrder_modResidueTag_normTag hr1 hrL) hr ha hb

/-- Fully presentation-free, `t`-free, and `htag_one`-free coprime-auxiliary residue-tag
orbit locking at `B₀ := L` and canonical `k_q := r * classDenominator ...`. -/
theorem Conductor.radicalOrder_coprime_orbit_locks_modResidue_canonical
    {M : PRAModel} {x : M.V}
    {N L A Ω aΩ r_a ζ ω Sig α₂ δ₂ q₂ r a b : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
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
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (hq₂ : le one q₂ ∈ theory M x)
    (hcop : (gcd (kummerLagrangeScale (op L A)
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L)) q₂ ≐ one)
      ∈ theory M x)
    (iα₂ : integerRect α₂ (N * phi L) one ∈ theory M x)
    (iδ₂ : integerRect δ₂ (N * phi L) one ∈ theory M x)
    (hval₂ : let p := radicalOrder N L A
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e
          (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L))
          p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory M x)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (ha : (cyclotomicOrder L).enlarged.Active M x a)
    (hb : (cyclotomicOrder L).enlarged.Active M x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  have ord_q := c.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := cyclotomicOrder L) ord_q
  have pres_q := OrderProgram.enlarged_presentations_at (p := cyclotomicOrder L) ord_q
    (class_modulus_mul ord_qe hr1)
  have hr : dvd r (r * classDenominator (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D)
      ∈ theory M x := of_derivation .nil (dvd_of_multiple (.eqRefl _))
  exact c.radicalOrder_coprime_orbit_locks_modResidue hL3 hdvd hN2 fldΩ hr_a hA_int hA_det
    hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow hq₂ hcop iα₂ iδ₂ hval₂ pres_q hr1 hrL hr ha hb

end PrincipalNormTagAndConductorOrbitLocking

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
