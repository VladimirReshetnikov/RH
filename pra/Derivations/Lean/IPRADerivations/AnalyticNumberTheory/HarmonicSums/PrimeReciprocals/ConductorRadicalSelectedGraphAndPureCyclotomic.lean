import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclotomicAutomorphismAndSubfieldKummer
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicContractionSelectedProjection
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderSelectedGraph
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RadicalOrderProgram

/-! # Ambient-conductor selected projections, graph covers, and pure-cyclotomic witnesses

Builds directly on `CyclotomicAutomorphismAndSubfieldKummer`,
`CyclicContractionSelectedProjection`, `MaximalOrderSelectedGraph`, and
`RadicalOrderProgram` to close two remaining gaps for computed radical orders
`radicalOrder N L A` over `cyclotomicOrder L`:

1. **Section 1 (`ConductorRadicalSelectedProjectionAndGraph`)**:
   - `Conductor.radicalOrder_selectedProjection_modResidue_of_conductor`
   - `Conductor.radicalOrder_tagImage_card_le_modResidue_of_conductor`
   - `Conductor.radicalOrder_maximalCyclicQuotient_card_le_of_conductor`
   - `Conductor.radicalOrder_maximalCyclicQuotient_card_eq_unimodular_of_conductor`
   - `Conductor.radicalOrder_maximalCyclicQuotient_card_eq_coprime_of_conductor`
   - `Conductor.radicalOrder_graphCovered_modResidue_of_conductor`
   - `Conductor.radicalOrder_graphCovered_swap_modResidue_of_conductor`

   Uses opaque atomic-`OrderProgram` helpers so Lean never unifies `q.d` with
   `q.enlarged.d` or unfolds `(cyclotomicOrder M).E` unnecessarily.

2. **Section 2 (`PureCyclotomicRadicalWitness`)**:
   Explicit pure-cyclotomic radicand `pureCyclotomicRadicand L b := basis (phi L) b`
   and ambient witness `pureCyclotomicWitness M N L b := C_M^(b * quo M (N * L)) · e_M`
   inside `(cyclotomicOrder M).E` when `N * L ∣ M`, automatically discharging
   `hA_int`, `hA_det`, `hω`, and `hSig_ω` purely from arithmetic divisibility and
   congruence hypotheses on `(M, L, N, b, k)`:
   - `pureCyclotomicRadicand_integerRows`
   - `pureCyclotomicRadicand_op_unit`
   - `Conductor.pureCyclotomicRadicand_op_det_nonzero`
   - `Conductor.pureCyclotomicWitness_root`
   - `Conductor.pureCyclotomicWitness_twist`
   - `Conductor.pureCyclotomic_radicalOrder_orderData`
   - `Conductor.pureCyclotomic_radicalOrder_cyclicInclusion`
   - `Conductor.pureCyclotomic_radicalOrder_selectedProjection_modResidue`
   - `Conductor.pureCyclotomic_radicalOrder_graphCovered_modResidue`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
  (baseTable base_operator base_period_of_family cyclotomic_algebra integer_basis
   op primitiveAction)
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant
  (isRatField isRatField_zero_or_nonzero_regRep)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular (matMul_zero_left zeroMat zeroMat_at)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (power power_add power_mul power_zero)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne scalarZero)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (determinant_congr_matEq identityMat matEq matEq_at matEq_of_eq matEq_refl matEq_symm
   matEq_trans matMul matMul_congr_left matMul_congr_right matMul_id_left subst_matEq
   subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder (nonzero_of_rationalEq)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul inRegAlg isCommRatAlg isRatAlg_rightUnit_at matMul_stdCol regRep regRep_congr_matEq
   regRep_stdCol stdCol subst_stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (blockPowerAction blockPowerAction_firstBlock blockShift_kummer_separates_of_coprime_aux
   blockShift_kummer_separates_of_integral_inv inst2_modResidueTag isBlockShiftTable
   kummerLagrangeInv kummerLagrangeScale lagrangeProd modResidueTag op_inRegAlg_cyclotomic
   radicalOrder_isBlockShiftTable radicalOrder_maximalCyclicQuotient_card_eq_of_separates
   rectKrylov rectKrylov_at regRep_power_unit)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi two_le_phi)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem subst_cons_shift_w106 {n : ℕ} (a A : PTm n) :
    Syn.subst (Fin.cons a var) (Syn.shift A) = A := by
  have h : Syn.subst (Fin.cons a var) (Syn.shift A) = Syn.subst var A := by
    simp only [Syn.shift, Syn.subst_subst, Syn.subst_var, Fin.cons_succ]
  rw [h, Syn.subst_id]

private theorem power_exp_congr_w106 {n : ℕ} {Γ : List (Fm PTm n)} (A d : PTm n) {a b : PTm n}
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] matEq (power A d a) (power A d b) d d := by
  have heq := Prf.eqCongr
    (power (Syn.shift A) (Syn.shift d) (var 0))
    (σ := Fin.cons a var) (σ' := Fin.cons b var)
    (fun j => Fin.cases h (fun i => .eqRefl (var i)) j)
  exact matEq_of_eq (by
    simpa only [RationalCyclicAction.subst_power, Syn.subst_var, Fin.cons_zero,
      subst_cons_shift_w106] using heq)

private theorem power_period_mul_w106 {n : ℕ} {Γ : List (Fm PTm n)} {A d K : PTm n} (q : PTm n)
    (hper : Γ ⊢[PRAAx] matEq (power A d K) (identityMat d) d d) :
    Γ ⊢[PRAAx] matEq (power A d (K * q)) (identityMat d) d d := by
  have h1 : Γ ⊢[PRAAx] matEq (power (power A d K) d q) (identityMat d) d d := by
    ipra_binduct q using [subst_matEq, RationalCyclicAction.subst_power,
      RationalMatrixAlgebra.subst_identityMat]
    · exact matEq_of_eq (power_zero (power A d K) d)
    · ipra_step [ih] with [hper] using [subst_matEq, RationalCyclicAction.subst_power,
        RationalMatrixAlgebra.subst_identityMat]
      ipra_scope j sh Δ
      exact matEq_trans (matEq_of_eq (RationalCyclicAction.power_succ _ _ _))
        (matEq_trans (matMul_congr_left _ (sh d) (sh d) (sh d) hper)
          (matEq_trans (matMul_id_left _ (sh d) (sh d)) ih))
  exact matEq_trans (power_exp_congr_w106 A d (mul_comm K q))
    (matEq_trans (matEq_symm (power_mul A d K q)) h1)

private theorem lt_of_two_add_le_w106 {n : ℕ} {Γ : List (Fm PTm n)} {B m : PTm n}
    (h : Γ ⊢[PRAAx] le (two + B) m) : Γ ⊢[PRAAx] lt B m := by
  have h1 : Γ ⊢[PRAAx] le (succ B) (two + B) := by
    have : Γ ⊢[PRAAx] two + B ≐ succ (succ B) := by
      change Γ ⊢[PRAAx] num 2 + B ≐ succ (succ B)
      ipra_ring
    exact le_congr (.eqRefl (succ B)) this.eqSymm (le_succ_self (succ B))
  exact le_trans h1 h

private theorem rem_one_eq_one_w106 {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n}
    (hd : Γ ⊢[PRAAx] le two d) : Γ ⊢[PRAAx] rem one d ≐ one := by
  have hpos : Γ ⊢[PRAAx] d ≐ succ (pred d) :=
    Common.pos_of_one_le (le_trans Common.one_le_two hd)
  exact (Division.div_mod_of_lt hpos hd).andE₂

private theorem mul_left_cancel_pos_w106 {n : ℕ} {Γ : List (Fm PTm n)} {L a b : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (h : Γ ⊢[PRAAx] L * a ≐ L * b) :
    Γ ⊢[PRAAx] a ≐ b := by
  have hLpos : Γ ⊢[PRAAx] L ≐ succ (pred L) := Common.pos_of_one_le hL
  have h0lt : Γ ⊢[PRAAx] lt zero L :=
    le_congr (.eqRefl one) hLpos.eqSymm (by ipra_le!)
  exact (euclid_unique ((add_zero (L * a)).eqTrans (h.eqTrans (add_zero (L * b)).eqSymm))
    h0lt h0lt).andE₁

private theorem scalarOne_ne_scalarZero_w106 {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] neg (RationalArgmin.rationalEq (scalarOne : PTm n) scalarZero) :=
  .impI (RationalPrimeValuationOrder.not_nonzero_of_rationalEq_zero Prf.hyp0
    RationalRepresentationOrder.scalar_one_nonzero)

private theorem dvd_of_dvd_mul_left_w106 {n : ℕ} {Γ : List (Fm PTm n)} {N L M : PTm n}
    (h : Γ ⊢[PRAAx] dvd (N * L) M) : Γ ⊢[PRAAx] dvd L M :=
  dvd_trans_all (dvd_of_multiple (Γ := Γ) (mul_comm N L)) h

private theorem rem_eq_one_of_dvd_w106 {n : ℕ} {Γ : List (Fm PTm n)} {m r L : PTm n}
    (hdvd : Γ ⊢[PRAAx] dvd r L) (hrem : Γ ⊢[PRAAx] rem m L ≐ rem one L) :
    Γ ⊢[PRAAx] rem m r ≐ rem one r := by
  have hfac := factor_of_dvd hdvd
  have hL_eq : Γ ⊢[PRAAx] L ≐ r * quo L r := hfac
  have hm_eq : Γ ⊢[PRAAx] m ≐ L * quo m L + rem one L :=
    (div_mod_eq m L).eqTrans (congrAdd (.eqRefl (L * quo m L)) hrem)
  have h1_eq : Γ ⊢[PRAAx] one ≐ L * quo one L + rem one L := div_mod_eq one L
  have hm_r : Γ ⊢[PRAAx] m ≐ rem one L + r * (quo L r * quo m L) :=
    hm_eq.eqTrans ((congrAdd (congrMul hL_eq (.eqRefl (quo m L))) (.eqRefl (rem one L))).eqTrans
      (by ipra_ring))
  have h1_r : Γ ⊢[PRAAx] one ≐ rem one L + r * (quo L r * quo one L) :=
    h1_eq.eqTrans ((congrAdd (congrMul hL_eq (.eqRefl (quo one L))) (.eqRefl (rem one L))).eqTrans
      (by ipra_ring))
  have hL_red := (congrAp2 remF hm_r (.eqRefl r)).eqTrans
    (Division.rem_add_mul (rem one L) r (quo L r * quo m L))
  have hR_red := (congrAp2 remF h1_r (.eqRefl r)).eqTrans
    (Division.rem_add_mul (rem one L) r (quo L r * quo one L))
  exact hL_red.eqTrans hR_red.eqSymm

private theorem coprime_of_rem_eq_one_w106 {n : ℕ} {Γ : List (Fm PTm n)} {r m : PTm n}
    (hr1 : Γ ⊢[PRAAx] le one r) (hm1 : Γ ⊢[PRAAx] le one m)
    (hrem : Γ ⊢[PRAAx] rem m r ≐ rem one r) :
    Γ ⊢[PRAAx] gcd r m ≐ one := by
  refine .orE (zero_or_succ (gcd r m)) ?_ ?_
  · let Δ := (gcd r m ≐ zero) :: Γ
    exact .botE _ (succ_ne_zero ((Common.pos_of_one_le hr1.wk).eqSymm.eqTrans
      (gcd_eq_zero (a := r) (b := m) Prf.hyp0)))
  · let Δ := (gcd r m ≐ succ (pred (gcd r m))) :: Γ
    have hd := gcd_dvd_at (Γ := Δ) (a := r) (b := m) Prf.hyp0
    have hrem_g := rem_eq_one_of_dvd_w106 hd.andE₁ hrem.wk
    have hfm := factor_of_dvd hd.andE₂
    have hrem_m0 : Δ ⊢[PRAAx] rem m (gcd r m) ≐ zero :=
      (congrAp2 remF (hfm.eqTrans (zero_add _).eqSymm) (.eqRefl (gcd r m))).eqTrans
        ((Division.rem_add_mul zero (gcd r m) (quo m (gcd r m))).eqTrans (rem_zero _))
    have hd1 : Δ ⊢[PRAAx] dvd (gcd r m) one :=
      hrem_g.eqSymm.eqTrans hrem_m0
    have _ := hm1
    exact le_antisymm (dvd_le_of_pos hd1 (Common.pos_of_one_le (le_refl one)))
      (le_congr (.eqRefl one) Prf.hyp0.eqSymm (by ipra_le!))

set_option maxHeartbeats 900000 in
private theorem opaque_modResidueOrbit_congruence
    {D : PRAModel} {x : D.V} {v u : OrderProgram} {k_s k_p r : PTm 1} {F₀ U : PTm 2}
    (ord_u : orderData u.E u.e u.d u.D ∈ theory D x)
    (pres_u : ClassPresentations D x u.E u.e u.d u.D k_p)
    (t : NormTag D x u.E u.d r F₀)
    (hr : dvd r k_p ∈ theory D x)
    (hhom : ClassHom D x v u k_s k_p U) :
    (u.tagImage (classResidueTag u.E u.e u.d u.D k_p F₀)
      (orbitReader v u U k_p)).ProductCongruence D x k_p :=
  ClassImage.product_congruence ord_u pres_u (t.congruence pres_u ord_u hr) hhom.orbit_congruence

-- ============================================================================
-- Section 1: Ambient-conductor SelectedProjection, cardinality, and graphCover
-- ============================================================================

section ConductorRadicalSelectedProjectionAndGraph

/-- Ambient-field-free, presentation-free, `t`-free, and `htag_one`-free
`SelectedProjection` at `F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`) and `B₀ := L`
from a conductor pair `(cL, cM)`. -/
theorem Conductor.radicalOrder_selectedProjection_modResidue_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k r : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN : le one N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    q.SelectedProjection p D x F G L N := by
  intro p q k_q U k_p ν W F G
  have hL : le one L ∈ theory D x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have c := cL.radicalOrder_cyclicInclusion_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω
  have orig : matEq (matMul (blockPowerAction U N (phi L)) (inclusion N (phi L)) p.d p.d q.d)
      (inclusion N (phi L)) p.d q.d ∈ theory D x :=
    ipra_fact [hN] => blockPowerAction_firstBlock hN (.eqRefl (N * phi L))
  have pres_p := OrderProgram.enlarged_presentations (p := p) c.inclusion.target
  have ord_q := cL.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := q) ord_q
  have pres_q := OrderProgram.enlarged_presentations_at (p := q) ord_q
    (class_modulus_mul ord_qe hr1)
  have t := cL.cyclotomicOrder_modResidueTag_normTag hr1 hrL
  have hr : dvd r k_q ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (.eqRefl (r * classDenominator q.enlarged.d q.enlarged.D)))
  exact c.residueOrbit_selectedProjection (B := L) orig pres_p pres_q t hr fun {_ m} pk hm hdeg hge => by
    have hcopL := ipra_fact [hm, hL, hge] =>
      coprime_of_pos_lt_prime hm hL (lt_of_two_add_le_w106 hge)
    have hord_p := c.inclusion.target
    have htab : isBlockShiftTable p.E q.E (op L A) N (phi L) (N * phi L) ∈ theory D x :=
      ipra_fact [hL] => radicalOrder_isBlockShiftTable N L A hL
    have cyc := cL.primitive_cycle (of_derivation .nil (dvd_refl L))
    have hremL := rem_eq_one_of_blockShift_integralCycle_unramified p q
      hord_p ord_q hN (of_derivation .nil (.eqRefl _)) htab hm pk hdeg hL hcopL cyc
    have hremr : (rem m r ≐ rem one r) ∈ theory D x :=
      ipra_fact [hrL, hremL] => rem_eq_one_of_dvd_w106 hrL hremL
    have hm1 : le one m ∈ theory D x := ipra_fact [hm] => le_trans Common.one_le_two hm.andE₁
    have hcopr : (gcd r m ≐ one) ∈ theory D x :=
      ipra_fact [hr1, hm1, hremr] => coprime_of_rem_eq_one_w106 hr1 hm1 hremr
    exact ⟨hcopr, by rwa [inst2_modResidueTag, inst2_modResidueTag]⟩

/-- Ambient-conductor tag-image cardinality upper bound `card ≤ N` at
`F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`). -/
theorem Conductor.radicalOrder_tagImage_card_le_modResidue_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k r : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN : le one N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    le (q.enlarged.tagImage F G).card N ∈ theory D x := by
  intro p q k_q U k_p ν W F G
  have c := cL.radicalOrder_cyclicInclusion_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω
  have proj := cL.radicalOrder_selectedProjection_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω hr1 hrL
  have ord_q := cL.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := q) ord_q
  have pres_p := OrderProgram.enlarged_presentations (p := p) c.inclusion.target
  have pres_q := OrderProgram.enlarged_presentations_at (p := q) ord_q
    (class_modulus_mul ord_qe hr1)
  have t := cL.cyclotomicOrder_modResidueTag_normTag hr1 hrL
  have hr : dvd r k_q ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (.eqRefl (r * classDenominator q.enlarged.d q.enlarged.D)))
  have hhom := c.cyclic.relativeNorm.classHom pres_p pres_q
  have cong : (q.enlarged.tagImage F G).ProductCongruence D x k_q :=
    opaque_modResidueOrbit_congruence ord_qe pres_q t hr hhom
  exact proj.card_le ord_q c.inclusion.target pres_q cong

/-- Ambient-conductor upper bound `(maximalCyclicQuotient p q ...).card ≤ N`. -/
theorem Conductor.radicalOrder_maximalCyclicQuotient_card_le_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN : le one N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    le (maximalCyclicQuotient p q (blockPowerAction U N (phi L)) (projection N (phi L)) N).card N
      ∈ theory D x := by
  intro p q U
  have c := cL.radicalOrder_cyclicInclusion_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω
  have orig : matEq (matMul (blockPowerAction U N (phi L)) (inclusion N (phi L)) p.d p.d q.d)
      (inclusion N (phi L)) p.d q.d ∈ theory D x :=
    ipra_fact [hN] => blockPowerAction_firstBlock hN (.eqRefl (N * phi L))
  exact c.maximalCyclicQuotient_card_le orig

set_option maxHeartbeats 1200000 in
/-- Ambient-conductor exact cardinality `(maximalCyclicQuotient p q ...).card ≐ N`
from an integral `kummerLagrangeInv` witness. -/
theorem Conductor.radicalOrder_maximalCyclicQuotient_card_eq_unimodular_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x)
    (iinv : integerRect (kummerLagrangeInv (op L A)
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L))
      (N * phi L) one ∈ theory D x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    ((maximalCyclicQuotient p q (blockPowerAction U N (phi L)) (projection N (phi L)) N).card ≐ N)
      ∈ theory D x := by
  intro p q U
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hL : le one L ∈ theory D x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have ord_p := cL.radicalOrder_orderData_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    hA_int hA_det hk_cop hk_mod hω hSig_ω
  have ord_q := cL.cyclotomic_order
  have dim : (p.d ≐ N * q.d) ∈ theory D x := of_derivation .nil (.eqRefl (N * phi L))
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory D x :=
    of_derivation .nil (matEq_refl _ _ _)
  have unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory D x :=
    of_derivation .nil (matEq_refl _ _ _)
  have htab : isBlockShiftTable p.E q.E (op L A) N q.d p.d ∈ theory D x :=
    ipra_fact [hL] => radicalOrder_isBlockShiftTable N L A hL
  have hB : inRegAlg q.E q.e q.d (op L A) ∈ theory D x :=
    ipra_fact [hL] => op_inRegAlg_cyclotomic A hL
  have hcyc := cL.primitiveCol_integralCycle hL3 hdvdN
  have f := blockShift_kummer_separates_of_integral_inv (p := p) (q := q) ord_p ord_q hN2
    dim unit_p unit_q htab hB hA_det hcyc iinv
  exact radicalOrder_maximalCyclicQuotient_card_eq_of_separates ord_p ord_q hN1 hL3 hcyc f

set_option maxHeartbeats 1200000 in
/-- Ambient-conductor exact cardinality `(maximalCyclicQuotient p q ...).card ≐ N`
from a coprime auxiliary Lagrange witness `(α₂, δ₂, q₂)`. -/
theorem Conductor.radicalOrder_maximalCyclicQuotient_card_eq_coprime_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k α₂ δ₂ q₂ : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x)
    (hq₂ : le one q₂ ∈ theory D x)
    (hcop : (gcd (kummerLagrangeScale (op L A)
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L)) q₂ ≐ one)
      ∈ theory D x)
    (iα₂ : integerRect α₂ (N * phi L) one ∈ theory D x)
    (iδ₂ : integerRect δ₂ (N * phi L) one ∈ theory D x)
    (hval₂ : let p := radicalOrder N L A
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e
          (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L))
          p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory D x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    ((maximalCyclicQuotient p q (blockPowerAction U N (phi L)) (projection N (phi L)) N).card ≐ N)
      ∈ theory D x := by
  intro p q U
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hL : le one L ∈ theory D x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have ord_p := cL.radicalOrder_orderData_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    hA_int hA_det hk_cop hk_mod hω hSig_ω
  have ord_q := cL.cyclotomic_order
  have dim : (p.d ≐ N * q.d) ∈ theory D x := of_derivation .nil (.eqRefl (N * phi L))
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory D x :=
    of_derivation .nil (matEq_refl _ _ _)
  have unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory D x :=
    of_derivation .nil (matEq_refl _ _ _)
  have htab : isBlockShiftTable p.E q.E (op L A) N q.d p.d ∈ theory D x :=
    ipra_fact [hL] => radicalOrder_isBlockShiftTable N L A hL
  have hB : inRegAlg q.E q.e q.d (op L A) ∈ theory D x :=
    ipra_fact [hL] => op_inRegAlg_cyclotomic A hL
  have hcyc := cL.primitiveCol_integralCycle hL3 hdvdN
  have f := blockShift_kummer_separates_of_coprime_aux (p := p) (q := q) ord_p ord_q hN2
    dim unit_p unit_q htab hB hA_det hcyc hq₂ hcop iα₂ iδ₂ hval₂
  exact radicalOrder_maximalCyclicQuotient_card_eq_of_separates ord_p ord_q hN1 hL3 hcyc f

/-- Ambient-conductor `BoundedClasses.graphCovered` from `rows` and `point` occurring
in the `modResidueTag × orbitReader` image of `(cyclotomicOrder L).enlarged`. -/
theorem Conductor.radicalOrder_graphCovered_modResidue_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k r w y y_r : PTm 1} {V : PTm 2}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN : le one N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (rows : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G := orbitReader p.enlarged q.enlarged W k_q
      ∀ i, lt i N ∈ theory D x → (q.enlarged.tagImage F G).Occurs D x (inst2 V i w) i)
    (point : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G := orbitReader p.enlarged q.enlarged W k_q
      (q.enlarged.tagImage F G).Occurs D x y y_r) :
    BoundedClasses.graphCovered D x V N w y y_r := by
  let p := radicalOrder N L A
  let q := cyclotomicOrder L
  let k_q := r * classDenominator q.enlarged.d q.enlarged.D
  let U := regRep q.E (phi L) (primitiveCol L N)
  let k_p := classDenominator p.d p.enlarged.D
  let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
  let W := normReader p.enlarged q.enlarged ν N k_p
  let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
  let G := orbitReader p.enlarged q.enlarged W k_q
  have c := cL.radicalOrder_cyclicInclusion_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω
  have proj := cL.radicalOrder_selectedProjection_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω hr1 hrL
  have ord_q := cL.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := q) ord_q
  have pres_p := OrderProgram.enlarged_presentations (p := p) c.inclusion.target
  have pres_q := OrderProgram.enlarged_presentations_at (p := q) ord_q
    (class_modulus_mul ord_qe hr1)
  have t := cL.cyclotomicOrder_modResidueTag_normTag hr1 hrL
  have hr : dvd r k_q ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (.eqRefl (r * classDenominator q.enlarged.d q.enlarged.D)))
  have hhom := c.cyclic.relativeNorm.classHom pres_p pres_q
  have cong : (q.enlarged.tagImage F G).ProductCongruence D x k_q :=
    opaque_modResidueOrbit_congruence ord_qe pres_q t hr hhom
  exact proj.graph ord_q c.inclusion.target pres_q cong rows point

/-- Swapped-coordinate variant of `Conductor.radicalOrder_graphCovered_modResidue_of_conductor`. -/
theorem Conductor.radicalOrder_graphCovered_swap_modResidue_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k r w y y_r : PTm 1} {V : PTm 2}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN : le one N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (rows : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G := orbitReader p.enlarged q.enlarged W k_q
      ∀ i, lt i N ∈ theory D x → (q.enlarged.tagImage F G).Occurs D x i (inst2 V i w))
    (point : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G := orbitReader p.enlarged q.enlarged W k_q
      (q.enlarged.tagImage F G).Occurs D x y_r y) :
    BoundedClasses.graphCovered D x V N w y y_r := by
  let p := radicalOrder N L A
  let q := cyclotomicOrder L
  let k_q := r * classDenominator q.enlarged.d q.enlarged.D
  let U := regRep q.E (phi L) (primitiveCol L N)
  let k_p := classDenominator p.d p.enlarged.D
  let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
  let W := normReader p.enlarged q.enlarged ν N k_p
  let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
  let G := orbitReader p.enlarged q.enlarged W k_q
  have c := cL.radicalOrder_cyclicInclusion_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω
  have proj := cL.radicalOrder_selectedProjection_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω hr1 hrL
  have ord_q := cL.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := q) ord_q
  have pres_p := OrderProgram.enlarged_presentations (p := p) c.inclusion.target
  have pres_q := OrderProgram.enlarged_presentations_at (p := q) ord_q
    (class_modulus_mul ord_qe hr1)
  have t := cL.cyclotomicOrder_modResidueTag_normTag hr1 hrL
  have hr : dvd r k_q ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (.eqRefl (r * classDenominator q.enlarged.d q.enlarged.D)))
  have hhom := c.cyclic.relativeNorm.classHom pres_p pres_q
  have cong : (q.enlarged.tagImage F G).ProductCongruence D x k_q :=
    opaque_modResidueOrbit_congruence ord_qe pres_q t hr hhom
  exact proj.graph_swap ord_q c.inclusion.target pres_q cong rows point

end ConductorRadicalSelectedProjectionAndGraph

-- ============================================================================
-- Section 2: Explicit pure-cyclotomic radical witness
-- ============================================================================

section PureCyclotomicRadicalWitness

/-- Pure-cyclotomic radicand representing `X^b` in `baseTable L`. -/
def pureCyclotomicRadicand {n : ℕ} (L b : PTm n) : PTm n :=
  CyclotomicPowerColumn.basis (phi L) b

private theorem subst_phi_w106 {n m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    Syn.subst σ (phi a) = phi (Syn.subst σ a) := by
  simp [phi, subst_ap2]

ipra_subst pureCyclotomicRadicand [CyclotomicPowerColumn.subst_basis, subst_phi_w106]

/-- Pure-cyclotomic witness `ζ_M^(b · M/(NL))` as a coordinate column in `baseTable M`. -/
def pureCyclotomicWitness {n : ℕ} (M N L b : PTm n) : PTm n :=
  matMul (power (entry (baseTable M) one) (phi M) (b * quo M (N * L)))
    (stdCol (phi M) zero) (phi M) (phi M) one

ipra_subst pureCyclotomicWitness [subst_matMul, RationalCyclicAction.subst_power,
  LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,
  CyclotomicPowerColumn.subst_baseTable, subst_stdCol, subst_phi_w106,
  quo, subst_ap2, PTm.subst_zero, InductTactics.subst_one]

/-- `pureCyclotomicRadicand L b` has integer rows whenever `b < phi L`. -/
theorem pureCyclotomicRadicand_integerRows {n : ℕ} {Γ : List (Fm PTm n)} {L b : PTm n}
    (hb : Γ ⊢[PRAAx] lt b (phi L)) :
    Γ ⊢[PRAAx] integerRows (pureCyclotomicRadicand L b) (phi L) zero :=
  integer_basis hb

/-- `op L (pureCyclotomicRadicand L b)` maps the unit column to `stdCol (phi L) b`. -/
theorem pureCyclotomicRadicand_op_unit {n : ℕ} {Γ : List (Fm PTm n)} {L b : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hb : Γ ⊢[PRAAx] lt b (phi L)) :
    Γ ⊢[PRAAx] matEq (matMul (op L (pureCyclotomicRadicand L b)) (stdCol (phi L) zero)
        (phi L) (phi L) one)
      (stdCol (phi L) b) (phi L) one := by
  have h1 := matEq_symm (base_operator hL hb)
  have h2 := isRatAlg_rightUnit_at (cyclotomic_algebra hL).andE₁ hb
  exact matEq_trans (matMul_congr_left (stdCol (phi L) zero) (phi L) (phi L) one h1) h2

private theorem pureCyclotomicRadicand_op_det_nonzero_ctx {n : ℕ} {Γ : List (Fm PTm n)}
    {L b : PTm n}
    (fldL : Γ ⊢[PRAAx] isRatField (baseTable L) (stdCol (phi L) zero) (phi L))
    (hL : Γ ⊢[PRAAx] le one L)
    (hb : Γ ⊢[PRAAx] lt b (phi L)) :
    Γ ⊢[PRAAx] nonzero (determinant (op L (pureCyclotomicRadicand L b)) (phi L)) := by
  have hd : Γ ⊢[PRAAx]
      nonzero (determinant (regRep (baseTable L) (phi L) (stdCol (phi L) b)) (phi L)) := by
    refine .orE (isRatField_zero_or_nonzero_regRep fldL (stdCol (phi L) b)) ?_ Prf.hyp0
    let Δ := matEq (regRep (baseTable L) (phi L) (stdCol (phi L) b))
      (zeroMat (phi L) (phi L)) (phi L) (phi L) :: Γ
    have hz : Δ ⊢[PRAAx] matEq (regRep (baseTable L) (phi L) (stdCol (phi L) b))
        (zeroMat (phi L) (phi L)) (phi L) (phi L) := Prf.hyp0
    have hmul_zero := matMul_congr_left (Γ := Δ) (stdCol (phi L) zero) (phi L) (phi L) one hz
    have hR := matEq_trans hmul_zero (matMul_zero_left (phi L) (phi L) one (stdCol (phi L) zero))
    have hreg_op : Δ ⊢[PRAAx] matEq (regRep (baseTable L) (phi L) (stdCol (phi L) b))
        (op L (pureCyclotomicRadicand L b)) (phi L) (phi L) :=
      matEq_trans (regRep_stdCol (baseTable L) (phi L) b hb.wk) (base_operator hL.wk hb.wk)
    have hL_u : Δ ⊢[PRAAx] matEq
        (matMul (regRep (baseTable L) (phi L) (stdCol (phi L) b)) (stdCol (phi L) zero)
          (phi L) (phi L) one)
        (stdCol (phi L) b) (phi L) one :=
      matEq_trans
        (matMul_congr_left (stdCol (phi L) zero) (phi L) (phi L) one hreg_op)
        (pureCyclotomicRadicand_op_unit hL.wk hb.wk)
    have hcol_z := matEq_trans (matEq_symm hL_u) hR
    have hcell := matEq_at hcol_z hb.wk (le_refl one)
    have h1 := RationalStarAlgebraTraceForm.stdCol_diag (Γ := Δ) (phi L) b b hb.wk hb.wk (.eqRefl b)
    have h0 := zeroMat_at (Γ := Δ) (phi L) one b zero hb.wk (le_refl one)
    have hbad := RationalDivision.rationalEq_trans
      (RationalDivision.rationalEq_symm (RationalDivision.rationalEq_of_eq h1))
      (RationalDivision.rationalEq_trans hcell (RationalDivision.rationalEq_of_eq h0))
    exact .botE _ (scalarOne_ne_scalarZero_w106.impE hbad)
  have heq : Γ ⊢[PRAAx] matEq (op L (pureCyclotomicRadicand L b))
      (regRep (baseTable L) (phi L) (stdCol (phi L) b)) (phi L) (phi L) :=
    matEq_symm (matEq_trans (regRep_stdCol (baseTable L) (phi L) b hb) (base_operator hL hb))
  exact nonzero_of_rationalEq hd
    (determinant_congr_matEq (op L (pureCyclotomicRadicand L b))
      (regRep (baseTable L) (phi L) (stdCol (phi L) b)) (phi L) heq)

/-- `determinant (op L (pureCyclotomicRadicand L b)) (phi L)` is nonzero for every
factored conductor `cL : Conductor D x L` (`3 ≤ L`) and `b < phi L`. -/
theorem Conductor.pureCyclotomicRadicand_op_det_nonzero
    {D : PRAModel} {x : D.V} {L b : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x) :
    nonzero (determinant (op L (pureCyclotomicRadicand L b)) (phi L)) ∈ theory D x := by
  have fldL := cL.base_field
  have hL : le one L ∈ theory D x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  exact ipra_fact [fldL, hL, hb] => pureCyclotomicRadicand_op_det_nonzero_ctx fldL hL hb

private theorem pureCyclotomicWitness_root_ctx {n : ℕ} {Γ : List (Fm PTm n)}
    {N L M b : PTm n}
    (hM3 : Γ ⊢[PRAAx] le (succ two) M)
    (hL : Γ ⊢[PRAAx] le one L)
    (hdvdNL : Γ ⊢[PRAAx] dvd (N * L) M)
    (hb : Γ ⊢[PRAAx] lt b (phi L))
    (commM : Γ ⊢[PRAAx] isCommRatAlg (baseTable M) (stdCol (phi M) zero) (phi M)) :
    Γ ⊢[PRAAx] matEq (matMul (power (regRep (baseTable M) (phi M)
          (pureCyclotomicWitness M N L b)) (phi M) N)
        (stdCol (phi M) zero) (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (stdCol (phi M) zero) (phi M) (phi L))
        (matMul (op L (pureCyclotomicRadicand L b)) (stdCol (phi L) zero) (phi L) (phi L) one)
        (phi M) (phi L) one)
      (phi M) one := by
  let d := phi M
  let E := baseTable M
  let e := stdCol d zero
  let C_M := entry E one
  let t := b * quo M (N * L)
  have hdM := two_le_phi hM3
  have hregC : Γ ⊢[PRAAx] matEq (regRep E d (matMul C_M e d d one)) C_M d d :=
    matEq_trans (regRep_congr_matEq (isRatAlg_rightUnit_at commM.andE₁ hdM))
      (regRep_stdCol E d one hdM)
  have hregω : Γ ⊢[PRAAx] matEq (regRep E d (pureCyclotomicWitness M N L b))
      (power C_M d t) d d := by
    unfold pureCyclotomicWitness
    have h1 := matMul_congr_left e d d one (power_congr_matEq t (matEq_symm hregC))
    exact matEq_trans (regRep_congr_matEq h1)
      (matEq_trans (regRep_power_unit t commM) (power_congr_matEq t hregC))
  have hdvdL : Γ ⊢[PRAAx] dvd L M := dvd_of_dvd_mul_left_w106 hdvdNL
  have hqM : Γ ⊢[PRAAx] quo M L ≐ N * quo M (N * L) := by
    have h1 := factor_of_dvd hdvdL
    have h2 := factor_of_dvd hdvdNL
    have heq : Γ ⊢[PRAAx] L * quo M L ≐ L * (N * quo M (N * L)) :=
      h1.eqSymm.eqTrans (h2.eqTrans (by ipra_ring))
    exact mul_left_cancel_pos_w106 hL heq
  have hexp : Γ ⊢[PRAAx] N * t ≐ b * quo M L :=
    (by ipra_ring : Γ ⊢[PRAAx] N * (b * quo M (N * L)) ≐ b * (N * quo M (N * L))).eqTrans
      (congrMul (.eqRefl b) hqM.eqSymm)
  have hLHS : Γ ⊢[PRAAx] matEq
      (matMul (power (regRep E d (pureCyclotomicWitness M N L b)) d N) e d d one)
      (matMul (power (primitiveAction M L) d b) e d d one) d one := by
    have h1 := matMul_congr_left e d d one (power_congr_matEq N hregω)
    have h2 := matMul_congr_left e d d one (power_mul (Γ := Γ) C_M d t N)
    have h3 := matMul_congr_left e d d one (power_exp_congr_w106 C_M d hexp)
    have h4 := matMul_congr_left e d d one (matEq_symm (power_mul (Γ := Γ) C_M d (quo M L) b))
    exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 h4))
  have hRHS : Γ ⊢[PRAAx] matEq
      (matMul (rectKrylov (primitiveAction M L) e d (phi L))
        (matMul (op L (pureCyclotomicRadicand L b)) (stdCol (phi L) zero) (phi L) (phi L) one)
        d (phi L) one)
      (matMul (power (primitiveAction M L) d b) e d d one) d one := by
    have hu := pureCyclotomicRadicand_op_unit hL hb
    have h1 := matMul_congr_right (rectKrylov (primitiveAction M L) e d (phi L)) d (phi L) one hu
    have h3 := rectKrylov_at (primitiveAction M L) e (r := d) hb
    exact matEq_trans h1 h3
  exact matEq_trans hLHS (matEq_symm hRHS)

/-- Pure-cyclotomic `hω`: `(regRep Ω r_a ω)^N · e_M ≈ rectKrylov (primitiveAction M L) e_M · (op L A · e_L)`
holds whenever `3 ≤ L`, `3 ≤ M`, `1 ≤ N`, `N * L ∣ M`, and `b < phi L`. -/
theorem Conductor.pureCyclotomicWitness_root
    {D : PRAModel} {x : D.V} {N L M b : PTm 1}
    (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (_hN : le one N ∈ theory D x)
    (hdvdNL : dvd (N * L) M ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x) :
    matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M)
          (pureCyclotomicWitness M N L b)) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L (pureCyclotomicRadicand L b)) (stdCol (phi L) zero) (phi L) (phi L) one)
        (phi M) (phi L) one)
      (phi M) one ∈ theory D x := by
  have hE : (cyclotomicOrder M).E = baseTable M := rfl
  have he : (cyclotomicOrder M).e = stdCol (phi M) zero := rfl
  rw [hE, he]
  have hL : le one L ∈ theory D x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have commM : isCommRatAlg (baseTable M) (stdCol (phi M) zero) (phi M) ∈ theory D x := by
    have ordM := cM.cyclotomic_order
    rw [hE, he] at ordM
    exact ipra_fact [ordM] => ordM.andE₁.andE₁
  exact ipra_fact [hM3, hL, hdvdNL, hb, commM] =>
    pureCyclotomicWitness_root_ctx hM3 hL hdvdNL hb commM

private theorem pureCyclotomicWitness_twist_ctx {n : ℕ} {Γ : List (Fm PTm n)}
    {N L M b k : PTm n}
    (hL3 : Γ ⊢[PRAAx] le (succ two) L)
    (hN2 : Γ ⊢[PRAAx] le two N)
    (hdvdN : Γ ⊢[PRAAx] dvd N L)
    (hdvdNL : Γ ⊢[PRAAx] dvd (N * L) M)
    (hk_modL : Γ ⊢[PRAAx] rem k L ≐ rem one L)
    (hk_quoN : Γ ⊢[PRAAx] rem (quo k L * b) N ≐ rem one N)
    (hcol : let C_M := entry (baseTable M) one
      let e_M := stdCol (phi M) zero
      Γ ⊢[PRAAx] matEq
        (matMul (cyclotomicAutomorphism M k)
          (matMul (power C_M (phi M) (b * quo M (N * L))) e_M (phi M) (phi M) one)
          (phi M) (phi M) one)
        (matMul (power C_M (phi M) (k * (b * quo M (N * L)))) e_M (phi M) (phi M) one)
        (phi M) one)
    (hper_M : Γ ⊢[PRAAx] matEq (power (entry (baseTable M) one) (phi M) M)
      (identityMat (phi M)) (phi M) (phi M)) :
    Γ ⊢[PRAAx] matEq (matMul (cyclotomicAutomorphism M k) (pureCyclotomicWitness M N L b)
        (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N))
        (pureCyclotomicWitness M N L b) (phi M) (phi M) one)
      (phi M) one := by
  let d := phi M
  let C_M := entry (baseTable M) one
  let e := stdCol d zero
  have hL : Γ ⊢[PRAAx] le one L := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (succ two)) hL3
  have hL2 : Γ ⊢[PRAAx] le two L := le_trans (by ipra_le! : Γ ⊢[PRAAx] le two (succ two)) hL3
  have hdvdL : Γ ⊢[PRAAx] dvd L M := dvd_of_dvd_mul_left_w106 hdvdNL
  have hqM : Γ ⊢[PRAAx] quo M L ≐ N * quo M (N * L) := by
    have h1 := factor_of_dvd hdvdL
    have h2 := factor_of_dvd hdvdNL
    exact mul_left_cancel_pos_w106 hL (h1.eqSymm.eqTrans (h2.eqTrans (by ipra_ring)))
  have hqLN : Γ ⊢[PRAAx] quo M L * quo L N ≐ L * quo M (N * L) := by
    have hLN := factor_of_dvd hdvdN
    have h1 := congrMul hqM (.eqRefl (quo L N))
    exact h1.eqTrans ((by ipra_ring : Γ ⊢[PRAAx] (N * quo M (N * L)) * quo L N ≐
      (N * quo L N) * quo M (N * L)).eqTrans (congrMul hLN.eqSymm (.eqRefl (quo M (N * L)))))
  have hremL1 : Γ ⊢[PRAAx] rem k L ≐ one := hk_modL.eqTrans (rem_one_eq_one_w106 hL2)
  have hk_eq : Γ ⊢[PRAAx] k ≐ L * quo k L + one :=
    (div_mod_eq k L).eqTrans (congrAdd (.eqRefl _) hremL1)
  have hremN1 : Γ ⊢[PRAAx] rem (quo k L * b) N ≐ one := hk_quoN.eqTrans (rem_one_eq_one_w106 hN2)
  have hqb_eq : Γ ⊢[PRAAx] quo k L * b ≐ N * quo (quo k L * b) N + one :=
    (div_mod_eq (quo k L * b) N).eqTrans (congrAdd (.eqRefl _) hremN1)
  have hM_eq := factor_of_dvd hdvdNL
  have hexp : Γ ⊢[PRAAx] k * (b * quo M (N * L)) ≐
      M * quo (quo k L * b) N + (quo M L * quo L N + b * quo M (N * L)) := by
    have h1 := congrMul hk_eq (.eqRefl (b * quo M (N * L)))
    have h2 : Γ ⊢[PRAAx] (L * quo k L + one) * (b * quo M (N * L)) ≐
        (quo k L * b) * (L * quo M (N * L)) + b * quo M (N * L) := by ipra_ring
    have h3 := congrAdd (congrMul hqb_eq (.eqRefl (L * quo M (N * L)))) (.eqRefl (b * quo M (N * L)))
    have h4 : Γ ⊢[PRAAx] (N * quo (quo k L * b) N + one) * (L * quo M (N * L)) + b * quo M (N * L) ≐
        ((N * L) * quo M (N * L)) * quo (quo k L * b) N + (L * quo M (N * L) + b * quo M (N * L)) := by
      ipra_ring
    have h5 := congrAdd (congrMul hM_eq.eqSymm (.eqRefl (quo (quo k L * b) N)))
      (congrAdd hqLN.eqSymm (.eqRefl (b * quo M (N * L))))
    exact h1.eqTrans (h2.eqTrans (h3.eqTrans (h4.eqTrans h5)))
  have hRHS_pow : Γ ⊢[PRAAx] matEq
      (matMul (power (primitiveAction M L) d (quo L N)) (pureCyclotomicWitness M N L b) d d one)
      (matMul (power C_M d (quo M L * quo L N + b * quo M (N * L))) e d d one) d one := by
    unfold pureCyclotomicWitness primitiveAction
    exact matEq_trans
      (matMul_congr_left _ d d one
        (matEq_trans (power_mul C_M d (quo M L) (quo L N))
          (power_exp_congr_w106 C_M d (mul_comm (quo L N) (quo M L)))))
      (matEq_trans
        (matEq_symm (RationalMatrixAlgebra.matMul_assoc
          (power C_M d (quo M L * quo L N)) (power C_M d (b * quo M (N * L))) e d d d one))
        (matMul_congr_left e d d one
          (matEq_symm (power_add C_M d (quo M L * quo L N) (b * quo M (N * L))))))
  have hpow_red : Γ ⊢[PRAAx] matEq
      (power C_M d (k * (b * quo M (N * L))))
      (power C_M d (quo M L * quo L N + b * quo M (N * L))) d d :=
    matEq_trans (power_exp_congr_w106 C_M d hexp)
      (matEq_trans (power_add C_M d (M * quo (quo k L * b) N) (quo M L * quo L N + b * quo M (N * L)))
        (matEq_trans (matMul_congr_left _ d d d (power_period_mul_w106 (quo (quo k L * b) N) hper_M))
          (matMul_id_left _ d d)))
  exact matEq_trans hcol (matEq_trans (matMul_congr_left e d d one hpow_red) (matEq_symm hRHS_pow))

/-- Pure-cyclotomic `hSig_ω`:
`cyclotomicAutomorphism M k · ω ≈ (primitiveAction M L)^(quo L N) · ω`
from purely arithmetic congruences `gcd k M ≐ 1`, `rem k L ≐ rem 1 L`, and
`rem (quo k L * b) N ≐ rem 1 N`. -/
theorem Conductor.pureCyclotomicWitness_twist
    {D : PRAModel} {x : D.V} {N L M b k : PTm 1}
    (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdNL : dvd (N * L) M ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_modL : (rem k L ≐ rem one L) ∈ theory D x)
    (hk_quoN : (rem (quo k L * b) N ≐ rem one N) ∈ theory D x) :
    matEq (matMul (cyclotomicAutomorphism M k) (pureCyclotomicWitness M N L b)
        (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N))
        (pureCyclotomicWitness M N L b) (phi M) (phi M) one)
      (phi M) one ∈ theory D x := by
  have hcol := cM.cyclotomicAutomorphism_power_col (t := b * quo M (N * L)) hM3 hk_cop
  have hper_M : matEq (power (entry (baseTable M) one) (phi M) M)
      (identityMat (phi M)) (phi M) (phi M) ∈ theory D x := by
    obtain ⟨A₀, G₀, build⟩ := cM.split_field
    obtain ⟨Γ, uses, ⟨_, family⟩, hM3'⟩ := (build.and (Supported.fact hM3)).obtain_context
    exact of_derivation uses (base_period_of_family (two_le_phi hM3') (fun q hq => family q hq))
  exact ipra_fact [hL3, hN2, hdvdN, hdvdNL, hk_modL, hk_quoN, hcol, hper_M] =>
    pureCyclotomicWitness_twist_ctx hL3 hN2 hdvdN hdvdNL hk_modL hk_quoN hcol hper_M

/-- Pure-arithmetic `orderData` for `radicalOrder N L (pureCyclotomicRadicand L b)`. -/
theorem Conductor.pureCyclotomic_radicalOrder_orderData
    {D : PRAModel} {x : D.V} {N L M b k : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdNL : dvd (N * L) M ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_modL : (rem k L ≐ rem one L) ∈ theory D x)
    (hk_quoN : (rem (quo k L * b) N ≐ rem one N) ∈ theory D x) :
    let A := pureCyclotomicRadicand L b
    orderData (radicalOrder N L A).E (radicalOrder N L A).e (N * phi L)
      (radicalOrder N L A).D ∈ theory D x := by
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hdvdL : dvd L M ∈ theory D x :=
    ipra_fact [hdvdNL] => dvd_of_dvd_mul_left_w106 hdvdNL
  exact cL.radicalOrder_orderData_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)

/-- Pure-arithmetic `CyclicInclusion` for `radicalOrder N L (pureCyclotomicRadicand L b)`
over `cyclotomicOrder L`. -/
theorem Conductor.pureCyclotomic_radicalOrder_cyclicInclusion
    {D : PRAModel} {x : D.V} {N L M b k : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdNL : dvd (N * L) M ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_modL : (rem k L ≐ rem one L) ∈ theory D x)
    (hk_quoN : (rem (quo k L * b) N ≐ rem one N) ∈ theory D x) :
    let p := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    CyclicInclusion D x p q (blockPowerAction U N (phi L)) (projection N (phi L))
      (inclusion N (phi L)) N := by
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hdvdL : dvd L M ∈ theory D x :=
    ipra_fact [hdvdNL] => dvd_of_dvd_mul_left_w106 hdvdNL
  exact cL.radicalOrder_cyclicInclusion_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)

/-- Pure-arithmetic `SelectedProjection` at `F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`)
and `B₀ := L` for `radicalOrder N L (pureCyclotomicRadicand L b)`. -/
theorem Conductor.pureCyclotomic_radicalOrder_selectedProjection_modResidue
    {D : PRAModel} {x : D.V} {N L M b k r : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdNL : dvd (N * L) M ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_modL : (rem k L ≐ rem one L) ∈ theory D x)
    (hk_quoN : (rem (quo k L * b) N ≐ rem one N) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x) :
    let p := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    q.SelectedProjection p D x F G L N := by
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hdvdL : dvd L M ∈ theory D x :=
    ipra_fact [hdvdNL] => dvd_of_dvd_mul_left_w106 hdvdNL
  exact cL.radicalOrder_selectedProjection_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)
    hr1 hrL

/-- Pure-arithmetic `BoundedClasses.graphCovered` at `F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`)
for `radicalOrder N L (pureCyclotomicRadicand L b)`. -/
theorem Conductor.pureCyclotomic_radicalOrder_graphCovered_modResidue
    {D : PRAModel} {x : D.V} {N L M b k r w y y_r : PTm 1} {V : PTm 2}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdNL : dvd (N * L) M ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_modL : (rem k L ≐ rem one L) ∈ theory D x)
    (hk_quoN : (rem (quo k L * b) N ≐ rem one N) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (rows : let p := radicalOrder N L (pureCyclotomicRadicand L b)
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G := orbitReader p.enlarged q.enlarged W k_q
      ∀ i, lt i N ∈ theory D x → (q.enlarged.tagImage F G).Occurs D x (inst2 V i w) i)
    (point : let p := radicalOrder N L (pureCyclotomicRadicand L b)
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G := orbitReader p.enlarged q.enlarged W k_q
      (q.enlarged.tagImage F G).Occurs D x y y_r) :
    BoundedClasses.graphCovered D x V N w y y_r := by
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hdvdL : dvd L M ∈ theory D x :=
    ipra_fact [hdvdNL] => dvd_of_dvd_mul_left_w106 hdvdNL
  exact cL.radicalOrder_graphCovered_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)
    hr1 hrL rows point

end PureCyclotomicRadicalWitness

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
