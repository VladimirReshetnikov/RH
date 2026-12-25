import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicConductorAction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiRange
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclotomicConductorOrder
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclotomicKrylovKummerRealization

/-! # Conductor-packaged Kummer realization for computed radical orders

Bridges `DescendingPrimeFactors.Conductor` (`CyclotomicConductorOrder` and
`CyclotomicConductorAction`) directly into `CyclotomicKrylovKummerRealization`,
discharging:

1. `ord_q : orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L) (cyclotomicOrder L).D ∈ theory M x`
2. the existential base vector `u₀ := primitiveCol L N` and its `integralCycle`
   certificate `hcyc` from `Conductor.primitive_cycle`
3. the twist equation `hSig_ω`, reducing it to the pure power action
   `Sig · ω ≈ (regRep Ω r_a ζ)^(L / N) · ω` with zero mention of `rectKrylov`,
   `primitiveCol`, `u₀`, or `algMul`.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
  (baseTable base_power lastPower op primitiveAction primitive_regular)
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant (isRatField)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (freePowers freePowers_at integralCycle power power_intertwine power_of_matEq
   power_succ power_zero subst_freePowers subst_power)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct (respects)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect wellFormedRect_regRep)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (determinant_congr_matEq identityMat matEq matEq_of_eq matEq_refl matEq_symm matEq_trans
   matMul matMul_assoc matMul_congr_left matMul_congr_right subst_identityMat subst_matEq
   subst_matMul wellFormedRect)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matSub matSub_congr_matEq subst_matSub)
open LeanProofs.IPRA.Analysis.RationalOrthogonalBasis (vecZero)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero subst_nonzero)
open LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder (nonzero_of_rationalEq)
open LeanProofs.IPRA.Analysis.RationalResidualBlock (integer_of_matEq)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding
  (determinant subst_determinant)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul inRegAlg inRegAlg_regRep isCommRatAlg isRatAlg regRep regRep_congr_matEq
   stdCol subst_stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (blockPowerAction kummerLagrangeInv kummerLagrangeScale lagrangeProd
   radicalOrder_isRatField_of_krylov_kummer radicalOrder_krylov_kummer_coprime_orbit_locks_residueTag
   radicalOrder_krylov_kummer_cyclicInclusion radicalOrder_krylov_kummer_eulerProjection
   radicalOrder_krylov_kummer_hilbert90 radicalOrder_krylov_kummer_unimodular_orbit_locks_residueTag
   radicalOrder_orderData_of_krylov_kummer rectKrylov rectKrylov_intertwine rectKrylov_zero
   regRep_power_unit)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi two_le_phi)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Canonical primitive root coordinate and integralCycle transport
-- ============================================================================

section CanonicalPrimitiveRootAndCycleTransport

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Coordinate vector of the canonical primitive `N`-th root action on `baseTable L`. -/
def primitiveCol (L N : PTm n) : PTm n :=
  matMul (primitiveAction L N) (stdCol (phi L) zero) (phi L) (phi L) one

private theorem subst_phi_w100 {m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    Syn.subst σ (phi a) = phi (Syn.subst σ a) := by
  simp [phi, subst_ap2]

ipra_subst primitiveCol [subst_matMul, CyclotomicPowerColumn.subst_primitiveAction,
  subst_stdCol, subst_phi_w100, PTm.subst_zero, InductTactics.subst_one]

/-- `regRep (baseTable L) (phi L) (primitiveCol L N)` agrees with `primitiveAction L N`. -/
theorem regRep_primitiveCol {L N : PTm n} (hL3 : Γ ⊢[PRAAx] le (succ two) L) :
    Γ ⊢[PRAAx] matEq (regRep (baseTable L) (phi L) (primitiveCol L N))
      (primitiveAction L N) (phi L) (phi L) := by
  have hL : Γ ⊢[PRAAx] le one L := le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hd : Γ ⊢[PRAAx] lt one (phi L) := two_le_phi hL3
  exact matEq_symm (primitive_regular N hL hd)

/-- Matrix powers respect `matEq`. -/
theorem power_congr_matEq {A B m : PTm n} (j : PTm n)
    (h : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] matEq (power A m j) (power B m j) m m := by
  ipra_binduct j using [subst_matEq, subst_power]
  · exact matEq_of_eq ((power_zero A m).eqTrans (power_zero B m).eqSymm)
  · ipra_step [ih] with [h] using [subst_matEq, subst_power]
    ipra_scope k sh Δ
    exact ipra_chain matEq_trans [
      matEq_of_eq (power_succ (sh A) (sh m) k),
      matMul_congr_left (power (sh A) (sh m) k) (sh m) (sh m) (sh m) h,
      matMul_congr_right (sh B) (sh m) (sh m) (sh m) ih,
      matEq_symm (matEq_of_eq (power_succ (sh B) (sh m) k))]

/-- Transports `integralCycle` to a well-formed regular matrix `V ≈ U`. -/
theorem integralCycle_of_matEq {E a U V d N : PTm n}
    (wfV : Γ ⊢[PRAAx] wellFormedRect V d d)
    (hV_reg : Γ ⊢[PRAAx] inRegAlg E a d V)
    (heq : Γ ⊢[PRAAx] matEq V U d d)
    (hcyc : Γ ⊢[PRAAx] integralCycle E a U d N) :
    Γ ⊢[PRAAx] integralCycle E a V d N := by
  have hU_int := hcyc.andE₂.andE₁
  have hU_per := hcyc.andE₂.andE₂.andE₁
  have hU_free := hcyc.andE₂.andE₂.andE₂
  have hV_int : Γ ⊢[PRAAx] integerRect V d d := integer_of_matEq wfV heq hU_int
  have hV_per : Γ ⊢[PRAAx] matEq (power V d N) (identityMat d) d d :=
    matEq_trans (power_congr_matEq N heq) hU_per
  have hV_free : Γ ⊢[PRAAx] freePowers V d N := by
    unfold freePowers
    ipra_enter [hj, ltj] with [heq, hU_free] using
      [subst_nonzero, subst_determinant, subst_matSub, subst_power, subst_identityMat,
       subst_matEq, subst_freePowers]
    ipra_scope j sh Δ
    have hnz := freePowers_at hU_free hj ltj
    have hsub := matSub_congr_matEq (power_congr_matEq j heq)
      (matEq_refl (identityMat (sh d)) (sh d) (sh d))
    exact nonzero_of_rationalEq hnz (determinant_congr_matEq _ _ (sh d) hsub)
  exact .andI hV_reg (.andI hV_int (.andI hV_per hV_free))

/-- Discharges `hcyc` for `primitiveCol L N` directly from `Conductor M x L` and `dvd N L`. -/
theorem Conductor.primitiveCol_integralCycle {M : PRAModel} {x : M.V} {L N : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x) :
    integralCycle (cyclotomicOrder L).E (cyclotomicOrder L).e
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) (phi L) N ∈ theory M x := by
  have ord_q := c.cyclotomic_order
  have cyc_act := c.primitive_cycle hdvd
  ipra_derive [ord_q, cyc_act, hL3]
  have alg := ord_q.andE₁.andE₁.andE₁
  have regV := inRegAlg_regRep (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
    (primitiveCol L N) alg
  exact integralCycle_of_matEq
    (wellFormedRect_regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N))
    regV (regRep_primitiveCol hL3) cyc_act

end CanonicalPrimitiveRootAndCycleTransport

-- ============================================================================
-- Section 2: Pure ambient Kummer twist reduction
-- ============================================================================

section AmbientKummerPowerActionReduction

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `rectKrylov` maps `primitiveCol L N` to `(regRep Ω r ζ)^(L / N) · aΩ`. -/
theorem rectKrylov_primitiveCol {L N Ω aΩ r ζ : PTm n}
    (hL3 : Γ ⊢[PRAAx] le (succ two) L)
    (hφ : Γ ⊢[PRAAx] lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r ζ) r (phi L)) aΩ r r one)
        (matMul (rectKrylov (regRep Ω r ζ) aΩ r (phi L)) (lastPower L) r (phi L) one) r one) :
    Γ ⊢[PRAAx] matEq
      (matMul (rectKrylov (regRep Ω r ζ) aΩ r (phi L)) (primitiveCol L N) r (phi L) one)
      (matMul (power (regRep Ω r ζ) r (quo L N)) aΩ r r one) r one := by
  have hL : Γ ⊢[PRAAx] le one L := le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hd : Γ ⊢[PRAAx] lt one (phi L) := two_le_phi hL3
  let T := regRep Ω r ζ
  let h := phi L
  let J₀ := rectKrylov T aΩ r h
  have hint := rectKrylov_intertwine (base_power hL) (hφ.impE hd)
  have hpow := power_intertwine (quo L N) hint
  unfold primitiveCol primitiveAction
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_assoc J₀ (power (entry (baseTable L) one) h (quo L N))
      (stdCol h zero) r h h one),
    matMul_congr_left (stdCol h zero) r h one (matEq_symm hpow),
    matMul_assoc (power T r (quo L N)) J₀ (stdCol h zero) r r h one,
    matMul_congr_right (power T r (quo L N)) r r one (rectKrylov_zero T aΩ (phi_positive hL))]

attribute [irreducible] primitiveCol

/-- Reduces `Sig · ω ≈ algMul Ω r ω (J₀ · primitiveCol L N)` to the pure power action
`Sig · ω ≈ (regRep Ω r ζ)^(L / N) · ω`. -/
theorem kummer_twist_col_of_power_action {L N Ω aΩ r ζ ω Sig : PTm n}
    (commΩ : Γ ⊢[PRAAx] isCommRatAlg Ω aΩ r)
    (hL3 : Γ ⊢[PRAAx] le (succ two) L)
    (hφ : Γ ⊢[PRAAx] lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r ζ) r (phi L)) aΩ r r one)
        (matMul (rectKrylov (regRep Ω r ζ) aΩ r (phi L)) (lastPower L) r (phi L) one) r one)
    (hSig_ω_pow : Γ ⊢[PRAAx] matEq (matMul Sig ω r r one)
      (matMul (power (regRep Ω r ζ) r (quo L N)) ω r r one) r one) :
    Γ ⊢[PRAAx] matEq (matMul Sig ω r r one)
      (algMul Ω r ω (matMul (rectKrylov (regRep Ω r ζ) aΩ r (phi L))
        (primitiveCol L N) r (phi L) one)) r one := by
  let v := matMul (power (regRep Ω r ζ) r (quo L N)) aΩ r r one
  let u := matMul (rectKrylov (regRep Ω r ζ) aΩ r (phi L)) (primitiveCol L N) r (phi L) one
  have hvu : Γ ⊢[PRAAx] matEq v u r one := matEq_symm (rectKrylov_primitiveCol hL3 hφ)
  exact ipra_chain matEq_trans [
    hSig_ω_pow,
    matMul_congr_left ω r r one (matEq_symm (regRep_power_unit (quo L N) commΩ)),
    algMul_comm commΩ v ω,
    matMul_congr_right (regRep Ω r ω) r r one hvu]

end AmbientKummerPowerActionReduction

-- ============================================================================
-- Section 3: Conductor-packaged Kummer theorems for radicalOrder N L A
-- ============================================================================

section ConductorPackagedKummerRadicalOrder

/-- Full `orderData` for `radicalOrder N L A` directly from `Conductor M x L`,
`dvd N L`, and the pure ambient power-action Kummer twist. -/
theorem Conductor.radicalOrder_orderData
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig : PTm 1}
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
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x) :
    orderData (radicalOrder N L A).E (radicalOrder N L A).e (N * phi L)
      (radicalOrder N L A).D ∈ theory M x := by
  have ord_q := c.cyclotomic_order
  have hcyc := c.primitiveCol_integralCycle hL3 hdvd
  ipra_derive [ord_q, hL3, hN, fldΩ, hr_a, hA_int, hA_det, hcyc, hφ, hω, hresp,
    hSig_unit, hSig_ζ, hSig_ω_pow]
  have hL := le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hSig_ω := kummer_twist_col_of_power_action fldΩ.andE₁ hL3 hφ hSig_ω_pow
  exact radicalOrder_orderData_of_krylov_kummer ord_q.andE₁ hN hL hr_a hA_int fldΩ hA_det
    hcyc.andE₂.andE₂.andE₂ hφ hω hresp hSig_unit hSig_ζ hSig_ω

/-- `CyclicInclusion` for `radicalOrder N L A` over `cyclotomicOrder L` directly from
`Conductor M x L`, `dvd N L`, and the pure ambient power-action Kummer twist. -/
theorem Conductor.radicalOrder_cyclicInclusion
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig : PTm 1}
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
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    CyclicInclusion M x p q (blockPowerAction U N (phi L)) (projection N (phi L))
      (inclusion N (phi L)) N := by
  have ord_q := c.cyclotomic_order
  have hcyc := c.primitiveCol_integralCycle hL3 hdvd
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hSig_ω : matEq (matMul Sig ω r_a r_a one)
      (algMul Ω r_a ω (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (primitiveCol L N) r_a (phi L) one)) r_a one ∈ theory M x :=
    ipra_fact [fldΩ, hL3, hφ, hSig_ω_pow] =>
      kummer_twist_col_of_power_action fldΩ.andE₁ hL3 hφ hSig_ω_pow
  exact radicalOrder_krylov_kummer_cyclicInclusion ord_q fldΩ hr_a hN hL hA_int hA_det hcyc
    hφ hω hresp hSig_unit hSig_ζ hSig_ω

/-- Automatic integral degree-`N` (`N ≥ 2`) Hilbert 90 on `(radicalOrder N L A).enlarged`
directly from `Conductor M x L`, `dvd N L`, and the pure ambient power-action Kummer twist. -/
theorem Conductor.radicalOrder_hilbert90
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig W r : PTm 1}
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
    (iw : integerRect W (N * phi L) one ∈ theory M x) (hr : le one r ∈ theory M x)
    (hn : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let U := regRep q.E (phi L) (primitiveCol L N)
      matEq (inst2 (cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L)))
        (projection N (phi L)) N) W (var 0))
        (scaleMat (natCode (pw r N)) q.enlarged.e q.d one) q.d one ∈ theory M x) :
    let p := radicalOrder N L A
    let V := transportMatrix p p (blockPowerAction
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L))
    let γ := RationalCyclicProduct.twistedWitness p.enlarged.E V p.d W r N
    (integerRect γ p.d one ⋏ neg (vecZero γ p.d) ⋏
      matEq (algMul p.enlarged.E p.d W (matMul V γ p.d p.d one))
        (scaleMat (natCode r) γ p.d one) p.d one) ∈ theory M x := by
  have ord_q := c.cyclotomic_order
  have hcyc := c.primitiveCol_integralCycle hL3 hdvd
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hSig_ω : matEq (matMul Sig ω r_a r_a one)
      (algMul Ω r_a ω (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (primitiveCol L N) r_a (phi L) one)) r_a one ∈ theory M x :=
    ipra_fact [fldΩ, hL3, hφ, hSig_ω_pow] =>
      kummer_twist_col_of_power_action fldΩ.andE₁ hL3 hφ hSig_ω_pow
  exact radicalOrder_krylov_kummer_hilbert90 ord_q fldΩ hr_a hN2 hL hA_int hA_det hcyc
    hφ hω hresp hSig_unit hSig_ζ hSig_ω iw hr hn

/-- End-to-end `EulerProjection` for `radicalOrder N L A` over `cyclotomicOrder L`
directly from `Conductor M x L`, `dvd N L`, and the pure ambient power-action Kummer twist. -/
theorem Conductor.radicalOrder_eulerProjection
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig k_q r B₀ : PTm 1} {F₀ : PTm 2}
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
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    q.EulerProjection p M x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) B₀ N := by
  have ord_q := c.cyclotomic_order
  have hcyc := c.primitiveCol_integralCycle hL3 hdvd
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hSig_ω : matEq (matMul Sig ω r_a r_a one)
      (algMul Ω r_a ω (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (primitiveCol L N) r_a (phi L) one)) r_a one ∈ theory M x :=
    ipra_fact [fldΩ, hL3, hφ, hSig_ω_pow] =>
      kummer_twist_col_of_power_action fldΩ.andE₁ hL3 hφ hSig_ω_pow
  exact radicalOrder_krylov_kummer_eulerProjection ord_q fldΩ hr_a hN hL hA_int hA_det hcyc
    hφ hω hresp hSig_unit hSig_ζ hSig_ω pres_q t hr htag_one

/-- Sample-free, embedding-free, conductor-packaged residue-tag orbit locking for
`radicalOrder N L A` over `cyclotomicOrder L` when `kummerLagrangeInv` is integral. -/
theorem Conductor.radicalOrder_unimodular_orbit_locks_residueTag
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig k_q r B₀ a b : PTm 1} {F₀ : PTm 2}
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
    let U := regRep q.E (phi L) (primitiveCol L N)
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
  have ord_q := c.cyclotomic_order
  have hcyc := c.primitiveCol_integralCycle hL3 hdvd
  have hSig_ω : matEq (matMul Sig ω r_a r_a one)
      (algMul Ω r_a ω (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (primitiveCol L N) r_a (phi L) one)) r_a one ∈ theory M x :=
    ipra_fact [fldΩ, hL3, hφ, hSig_ω_pow] =>
      kummer_twist_col_of_power_action fldΩ.andE₁ hL3 hφ hSig_ω_pow
  exact radicalOrder_krylov_kummer_unimodular_orbit_locks_residueTag ord_q fldΩ hr_a hN2 hL3
    hA_int hA_det hcyc hφ hω hresp hSig_unit hSig_ζ hSig_ω iinv pres_q t hr htag_one ha hb

/-- Sample-free, embedding-free, conductor-packaged residue-tag orbit locking for
`radicalOrder N L A` over `cyclotomicOrder L` from the denominator-cleared Kummer witness
paired with one coprime auxiliary Lagrange pair `(α₂, δ₂, q₂)`. -/
theorem Conductor.radicalOrder_coprime_orbit_locks_residueTag
    {M : PRAModel} {x : M.V}
    {N L A Ω aΩ r_a ζ ω Sig α₂ δ₂ q₂ k_q r B₀ a b : PTm 1} {F₀ : PTm 2}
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
    let U := regRep q.E (phi L) (primitiveCol L N)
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
  have ord_q := c.cyclotomic_order
  have hcyc := c.primitiveCol_integralCycle hL3 hdvd
  have hSig_ω : matEq (matMul Sig ω r_a r_a one)
      (algMul Ω r_a ω (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (primitiveCol L N) r_a (phi L) one)) r_a one ∈ theory M x :=
    ipra_fact [fldΩ, hL3, hφ, hSig_ω_pow] =>
      kummer_twist_col_of_power_action fldΩ.andE₁ hL3 hφ hSig_ω_pow
  exact radicalOrder_krylov_kummer_coprime_orbit_locks_residueTag ord_q fldΩ hr_a hN2 hL3
    hA_int hA_det hcyc hφ hω hresp hSig_unit hSig_ζ hSig_ω hq₂ hcop iα₂ iδ₂ hval₂ pres_q t hr
    htag_one ha hb

end ConductorPackagedKummerRadicalOrder

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
