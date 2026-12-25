import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ArbitraryDivisorPureCyclotomicAndEncodedGraph

/-! # General-radicand encoded orbit-quotient graphs and locked coset-row characterization

Extends the consecutive coset-encoder machinery (`G_enc := (orbitQuotient ...).encoder`)
from `ArbitraryDivisorPureCyclotomicAndEncodedGraph` to **arbitrary radicands `A`** over
any conductor pair `(cL, cM)`, and establishes the exact `Occurs` characterization and
automatic `rows` discharge under unimodular or coprime Lagrange orbit locking:

1. **Section 1 (`GeneralConductorEncodedOrbitQuotient`)**:
   - `Conductor.radicalOrder_encoded_selectedProjection_modResidue_of_conductor`
   - `Conductor.radicalOrder_encoded_tagImage_card_le_modResidue_of_conductor`
   - `Conductor.radicalOrder_encoded_graphCovered_modResidue_of_conductor`
   - `Conductor.radicalOrder_encoded_graphCovered_swap_modResidue_of_conductor`
   - `Conductor.radicalOrder_encoded_occurs_principal`
   - `Conductor.radicalOrder_encoded_occurs_of_fullIdeal`
   - `Conductor.radicalOrder_encoded_occurs_coset_rep_of_conductor`

2. **Section 2 (`LockedCosetGraphCharacterizationAndAutomaticRows`)**:
   - `Conductor.radicalOrder_encoded_occurs_iff_of_locked`:
     `(q.enlarged.tagImage F Q.encoder).Occurs D x y i` holds **iff**
     `lt i Q.card ∈ theory D x ∧ (y ≐ inst2 F (inst2 Q.decoder i (var 0)) (var 0)) ∈ theory D x`
     whenever equal `G`-values force equal `F`-values on active classes.
   - `Conductor.radicalOrder_encoded_unimodular_occurs_iff_of_conductor`
   - `Conductor.radicalOrder_encoded_coprime_occurs_iff_of_conductor`
   - `Conductor.radicalOrder_encoded_unimodular_graphCovered_of_decoder_rows`
   - `Conductor.radicalOrder_encoded_coprime_graphCovered_of_decoder_rows`
   - `Conductor.radicalOrder_encoded_unimodular_voronoi_graphTests_of_decoder_rows`
   - `Conductor.radicalOrder_encoded_coprime_voronoi_graphTests_of_decoder_rows`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.CyclotomicPowerColumn (op primitiveAction)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (power)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat matEq matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (algMul regRep stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (representative)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (blockPowerAction blockPowerAction_firstBlock inst2_modResidueTag isBlockShiftTable
   kummerLagrangeInv kummerLagrangeScale lagrangeProd modResidueTag
   radicalOrder_isBlockShiftTable rectKrylov)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Local opaque helpers (prevents q.d / q.enlarged.d unification blowup)
-- ============================================================================

private theorem lt_of_two_add_le_w109 {n : ℕ} {Γ : List (Fm PTm n)} {B m : PTm n}
    (h : Γ ⊢[PRAAx] le (two + B) m) : Γ ⊢[PRAAx] lt B m := by
  have h1 : Γ ⊢[PRAAx] le (succ B) (two + B) := by
    have : Γ ⊢[PRAAx] two + B ≐ succ (succ B) := by
      change Γ ⊢[PRAAx] num 2 + B ≐ succ (succ B)
      ipra_ring
    exact le_congr (.eqRefl (succ B)) this.eqSymm (le_succ_self (succ B))
  exact le_trans h1 h

private theorem rem_eq_one_of_dvd_w109 {n : ℕ} {Γ : List (Fm PTm n)} {m r L : PTm n}
    (hdvd : Γ ⊢[PRAAx] dvd r L) (hrem : Γ ⊢[PRAAx] rem m L ≐ rem one L) :
    Γ ⊢[PRAAx] rem m r ≐ rem one r := by
  have hL_eq : Γ ⊢[PRAAx] L ≐ r * quo L r := factor_of_dvd hdvd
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

private theorem coprime_of_rem_eq_one_w109 {n : ℕ} {Γ : List (Fm PTm n)} {r m : PTm n}
    (hr1 : Γ ⊢[PRAAx] le one r) (hm1 : Γ ⊢[PRAAx] le one m)
    (hrem : Γ ⊢[PRAAx] rem m r ≐ rem one r) :
    Γ ⊢[PRAAx] gcd r m ≐ one := by
  refine .orE (zero_or_succ (gcd r m)) ?_ ?_
  · let Δ := (gcd r m ≐ zero) :: Γ
    exact .botE _ (succ_ne_zero ((Common.pos_of_one_le hr1.wk).eqSymm.eqTrans
      (gcd_eq_zero (a := r) (b := m) Prf.hyp0)))
  · let Δ := (gcd r m ≐ succ (pred (gcd r m))) :: Γ
    have hd := gcd_dvd_at (Γ := Δ) (a := r) (b := m) Prf.hyp0
    have hrem_g := rem_eq_one_of_dvd_w109 hd.andE₁ hrem.wk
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
private theorem opaque_enc_congr_w109
    {D : PRAModel} {x : D.V} {v u : OrderProgram} {k_s k_p r : PTm 1} {F₀ U : PTm 2}
    (ord_u : orderData u.E u.e u.d u.D ∈ theory D x)
    (pres_u : ClassPresentations D x u.E u.e u.d u.D k_p)
    (t : NormTag D x u.E u.d r F₀)
    (hr : dvd r k_p ∈ theory D x)
    (hhom : ClassHom D x v u k_s k_p U) :
    (u.tagImage (classResidueTag u.E u.e u.d u.D k_p F₀)
      (orbitQuotient v u U k_p).encoder).ProductCongruence D x k_p :=
  ClassImage.product_congruence ord_u pres_u
    (t.congruence pres_u ord_u hr)
    (ClassImage.ProductCongruence.encoder hhom.quotient_congruence)

set_option maxHeartbeats 900000 in
private theorem opaque_enc_zero_w109
    {D : PRAModel} {x : D.V} {v u : OrderProgram} {k_s k_p r T m J : PTm 1} {F₀ U : PTm 2}
    (ord_v : orderData v.E v.e v.d v.D ∈ theory D x)
    (ord_u : orderData u.E u.e u.d u.D ∈ theory D x)
    (pres_u : ClassPresentations D x u.E u.e u.d u.D k_p)
    (t : NormTag D x u.E u.d r F₀)
    (hr : dvd r k_p ∈ theory D x)
    (hhom : ClassHom D x v u k_s k_p U)
    (itT : integerRect T v.d one ∈ theory D x)
    (hm_pos : le one m ∈ theory D x)
    (hJ : fullIdeal u.E J u.d ∈ theory D x)
    (hwJ : (weight J u.d ≐ m) ∈ theory D x)
    (hcop : (gcd r m ≐ one) ∈ theory D x)
    (hval : (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory D x)
    (htag : (inst2 U (kernelAddress v.E v.e v.d v.D T m
        (classIndex v.E v.e v.d v.D (identityMat v.d))) (var 0) ≐
      classIndex u.E u.e u.d u.D J) ∈ theory D x) :
    let F := classResidueTag u.E u.e u.d u.D k_p F₀
    let G_enc := (orbitQuotient v u U k_p).encoder
    ((u.tagImage F G_enc).label (classIndex u.E u.e u.d u.D J) ≐ zero) ∈ theory D x := by
  intro F G_enc
  let img := u.tagImage F G_enc
  let a := classIndex u.E u.e u.d u.D J
  have ha : u.Active D x a := ipra_fact [ord_u, hJ] => (class_list ord_u hJ).andE₂.andE₁
  have hp : u.Active D x u.principal := ClassImage.principal_live (b := img) ord_u
  have hunit : (img.label u.principal ≐ zero) ∈ theory D x :=
    ipra_fact [ord_u] => ClassImage.label_principal (b := img) ord_u
  have hcop_w : (gcd r (weight J u.d) ≐ one) ∈ theory D x :=
    ipra_fact [hwJ, hcop] => (Gcd.congrGcd (.eqRefl r) hwJ).eqTrans hcop
  have hF_a := t.index pres_u ord_u hr hJ hcop_w
  have ho : fullIdeal u.E (identityMat u.d) u.d ∈ theory D x :=
    ipra_fact [ord_u] => order_ideal ord_u
  have hcop_1 : (gcd r (weight (identityMat u.d) u.d) ≐ one) ∈ theory D x :=
    of_derivation .nil ((Gcd.congrGcd (.eqRefl r) (RationalCosetCode.weight_id u.d)).eqTrans
      (DiophantineNumberTheory.Coprime.coprime_one r))
  have hF_1 := t.index pres_u ord_u hr ho hcop_1
  have hF_eq : (inst2 F a (var 0) ≐ inst2 F u.principal (var 0)) ∈ theory D x := by
    have h1 : (inst2 F a (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory D x :=
      ipra_fact [hF_a, hwJ, hval] =>
        hF_a.eqTrans ((congrInst2 F₀ hwJ (.eqRefl _)).eqTrans hval)
    have h2 : (inst2 F u.principal (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory D x :=
      ipra_fact [hF_1] =>
        hF_1.eqTrans (congrInst2 F₀ (RationalCosetCode.weight_id u.d) (.eqRefl _))
    exact ipra_fact [h1, h2] => h1.eqTrans h2.eqSymm
  have hi_act : v.Active D x (kernelAddress v.E v.e v.d v.D T m
      (classIndex v.E v.e v.d v.D (identityMat v.d))) :=
    ipra_fact [ord_v, itT, hm_pos] =>
      (kernel_address ord_v itT hm_pos (class_list ord_v (order_ideal ord_v)).andE₂.andE₁).andE₂.andE₁
  have hG_a : (inst2 G_enc a (var 0) ≐ zero) ∈ theory D x := by
    rw [ClassImage.encoder_at]
    exact (hhom.quotient_zero_iff ha).mpr ⟨_, hi_act, ipra_fact [htag] => htag.eqSymm⟩
  have hG_1 : (inst2 G_enc u.principal (var 0) ≐ zero) ∈ theory D x := by
    rw [ClassImage.encoder_at]
    exact ipra_fact [ord_u] => ClassImage.label_principal (b := orbitQuotient v u U k_p) ord_u
  have hG_eq : (inst2 G_enc a (var 0) ≐ inst2 G_enc u.principal (var 0)) ∈ theory D x :=
    ipra_fact [hG_a, hG_1] => hG_a.eqTrans hG_1.eqSymm
  have heq := (ClassImage.equal_tags (b := img) ord_u ha hp).mpr ⟨hF_eq, hG_eq⟩
  exact ipra_fact [heq, hunit] => heq.eqTrans hunit

set_option maxHeartbeats 900000 in
private theorem opaque_enc_selectedProjection_w109
    {D : PRAModel} {x : D.V} {v u : OrderProgram} {S P I n k_s k_p r B : PTm 1} {F₀ : PTm 2}
    (c : CyclicInclusion D x v u S P I n)
    (orig : matEq (matMul S I v.d v.d u.d) I v.d u.d ∈ theory D x)
    (pres_v : ClassPresentations D x v.enlarged.E v.enlarged.e v.enlarged.d v.enlarged.D k_s)
    (pres_u : ClassPresentations D x u.enlarged.E u.enlarged.e u.enlarged.d u.enlarged.D k_p)
    (t : NormTag D x u.enlarged.E u.enlarged.d r F₀)
    (hr : dvd r k_p ∈ theory D x)
    (htag_one : ∀ {T m : PTm 1},
      PrimeKernel D x v.enlarged.E v.enlarged.d m T →
      Primes.prime m ∈ theory D x →
      (kernelDegree v.enlarged.E (identityMat v.enlarged.d) v.enlarged.d T m ≐ m) ∈ theory D x →
      le (two + B) m ∈ theory D x →
      (gcd r m ≐ one) ∈ theory D x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory D x) :
    let ν := cyclicReader v u (transportMatrix v v S) P n
    let U := normReader v.enlarged u.enlarged ν n k_s
    let F := classResidueTag u.enlarged.E u.enlarged.e u.enlarged.d u.enlarged.D k_p F₀
    let G_enc := (orbitQuotient v.enlarged u.enlarged U k_p).encoder
    u.SelectedProjection v D x F G_enc B n := by
  intro ν U F G_enc
  have hord_v := (OrderProgram.enlarged_maximal (p := v) c.inclusion.target).data
  have hord_u := (OrderProgram.enlarged_maximal (p := u) c.inclusion.source).data
  have hhom : ClassHom D x v.enlarged u.enlarged k_s k_p U :=
    c.cyclic.relativeNorm.classHom pres_v pres_u
  have cong : (u.enlarged.tagImage F G_enc).ProductCongruence D x k_p :=
    opaque_enc_congr_w109 hord_u pres_u t hr hhom
  refine c.selectedProjection_of_contracted_zero orig pres_u cong ?_
  intro T W' R' m H' A' U' L' hkern hpair hpm hdeg hmod
  have hm_pos : le one m ∈ theory D x := ipra_fact [hpm] => le_of_lt hpm.andE₁
  let K := idealKernel v.enlarged.E (identityMat v.enlarged.d) v.enlarged.d T m
  let J := contractedIdeal v u I K
  have hK_full : fullIdeal v.enlarged.E K v.enlarged.d ∈ theory D x :=
    ipra_fact [hord_v, it := hkern.integral, hm_pos] =>
      kernel_full hord_v (order_ideal hord_v) it hm_pos
  have hJ_full : fullIdeal u.enlarged.E J u.enlarged.d ∈ theory D x := c.contracted hK_full
  have hwK : (weight K v.enlarged.d ≐ m) ∈ theory D x :=
    ipra_fact [hord_v, it := hkern.integral, hm_pos, hdeg] =>
      (order_kernel_weight hord_v it hm_pos).eqTrans hdeg
  have hprK : Primes.prime (weight K v.enlarged.d) ∈ theory D x :=
    ipra_fact [hwK, hpm] => LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr hwK.eqSymm hpm
  have hwJ : (weight J u.enlarged.d ≐ m) ∈ theory D x :=
    ipra_fact [h1 := c.contract_index hK_full hprK, hwK] => h1.eqTrans hwK
  obtain ⟨hcop, hval⟩ := htag_one hkern hpm hdeg hmod
  have htag := c.prime_kernel_tag pres_v hpair (ipra_fact [hdeg, hpm] =>
    LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr hdeg.eqSymm hpm)
  exact opaque_enc_zero_w109 hord_v hord_u pres_u t hr hhom hkern.integral hm_pos
    hJ_full hwJ hcop hval htag

set_option maxHeartbeats 900000 in
private theorem opaque_enc_occurs_iff_w109
    {D : PRAModel} {x : D.V} {v u : OrderProgram} {k_s k_p : PTm 1} {F U : PTm 2} {y i : PTm 1}
    (ord_u : orderData u.E u.e u.d u.D ∈ theory D x)
    (hhom : ClassHom D x v u k_s k_p U)
    (hlock : ∀ {a b : PTm 1}, u.Active D x a → u.Active D x b →
      (inst2 (orbitReader v u U k_p) a (var 0) ≐ inst2 (orbitReader v u U k_p) b (var 0)) ∈ theory D x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory D x) :
    let Q := orbitQuotient v u U k_p
    (u.tagImage F Q.encoder).Occurs D x y i ↔
      lt i Q.card ∈ theory D x ∧ (y ≐ inst2 F (inst2 Q.decoder i (var 0)) (var 0)) ∈ theory D x := by
  intro Q
  constructor
  · rintro ⟨a, ha, hy, hi⟩
    change (i ≐ inst2 Q.encoder a (var 0)) ∈ theory D x at hi
    rw [ClassImage.encoder_at] at hi
    have hlt_a : lt (Q.label a) Q.card ∈ theory D x :=
      ClassImage.in_range (d := Q) ord_u ha
    have hlt_i : lt i Q.card ∈ theory D x :=
      ipra_fact [hi, hlt_a] => le_congr (congrSucc hi.eqSymm) (.eqRefl Q.card) hlt_a
    obtain ⟨hact_i, hlab_i⟩ := hhom.representative hlt_i
    have hlab_eq : (Q.label a ≐ Q.label (inst2 Q.decoder i (var 0))) ∈ theory D x :=
      ipra_fact [hi, hlab_i] => hi.eqSymm.eqTrans hlab_i.eqSymm
    have hG_eq : (inst2 (orbitReader v u U k_p) a (var 0) ≐
        inst2 (orbitReader v u U k_p) (inst2 Q.decoder i (var 0)) (var 0)) ∈ theory D x :=
      ((ClassImage.equal_tags (b := Q) ord_u ha hact_i).mp hlab_eq).1
    have hF_eq := hlock ha hact_i hG_eq
    exact ⟨hlt_i, ipra_fact [hy, hF_eq] => hy.eqTrans hF_eq⟩
  · rintro ⟨hlt_i, hy⟩
    obtain ⟨hact_i, hlab_i⟩ := hhom.representative hlt_i
    refine ⟨inst2 Q.decoder i (var 0), hact_i, hy, ?_⟩
    change (i ≐ inst2 Q.encoder (inst2 Q.decoder i (var 0)) (var 0)) ∈ theory D x
    rw [ClassImage.encoder_at]
    exact ipra_fact [hlab_i] => hlab_i.eqSymm

-- ============================================================================
-- Section 1: General-radicand encoded orbit-quotient theorems
-- ============================================================================

section GeneralConductorEncodedOrbitQuotient

/-- General-radicand `SelectedProjection` for the consecutive coset encoder
`G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder` over `(cL, cM)`. -/
theorem Conductor.radicalOrder_encoded_selectedProjection_modResidue_of_conductor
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
    let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
    q.SelectedProjection p D x F G_enc L N := by
  intro p q k_q U k_p ν W F G_enc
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
  exact opaque_enc_selectedProjection_w109 c orig pres_p pres_q t hr fun {_ m} pk hm hdeg hge => by
    have hcopL := ipra_fact [hm, hL, hge] =>
      coprime_of_pos_lt_prime hm hL (lt_of_two_add_le_w109 hge)
    have hord_p := c.inclusion.target
    have htab : isBlockShiftTable p.E q.E (op L A) N (phi L) (N * phi L) ∈ theory D x :=
      ipra_fact [hL] => radicalOrder_isBlockShiftTable N L A hL
    have cyc := cL.primitive_cycle (of_derivation .nil (dvd_refl L))
    have hremL := rem_eq_one_of_blockShift_integralCycle_unramified p q
      hord_p ord_q hN (of_derivation .nil (.eqRefl _)) htab hm pk hdeg hL hcopL cyc
    have hremr : (rem m r ≐ rem one r) ∈ theory D x :=
      ipra_fact [hrL, hremL] => rem_eq_one_of_dvd_w109 hrL hremL
    have hm1 : le one m ∈ theory D x := ipra_fact [hm] => le_trans Common.one_le_two hm.andE₁
    have hcopr : (gcd r m ≐ one) ∈ theory D x :=
      ipra_fact [hr1, hm1, hremr] => coprime_of_rem_eq_one_w109 hr1 hm1 hremr
    exact ⟨hcopr, by rwa [inst2_modResidueTag, inst2_modResidueTag]⟩

/-- General-radicand tag-image cardinality upper bound `card ≤ N` for the encoded orbit quotient. -/
theorem Conductor.radicalOrder_encoded_tagImage_card_le_modResidue_of_conductor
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
    let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
    le (q.enlarged.tagImage F G_enc).card N ∈ theory D x := by
  intro p q k_q U k_p ν W F G_enc
  have c := cL.radicalOrder_cyclicInclusion_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω
  have proj := cL.radicalOrder_encoded_selectedProjection_modResidue_of_conductor cM hL3 hM3
    hdvdN hdvdL hN hA_int hA_det hk_cop hk_mod hω hSig_ω hr1 hrL
  have ord_q := cL.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := q) ord_q
  have pres_p := OrderProgram.enlarged_presentations (p := p) c.inclusion.target
  have pres_q := OrderProgram.enlarged_presentations_at (p := q) ord_q
    (class_modulus_mul ord_qe hr1)
  have t := cL.cyclotomicOrder_modResidueTag_normTag hr1 hrL
  have hr : dvd r k_q ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (.eqRefl (r * classDenominator q.enlarged.d q.enlarged.D)))
  have hhom := c.cyclic.relativeNorm.classHom pres_p pres_q
  have cong : (q.enlarged.tagImage F G_enc).ProductCongruence D x k_q :=
    opaque_enc_congr_w109 ord_qe pres_q t hr hhom
  exact proj.card_le ord_q c.inclusion.target pres_q cong

/-- General-radicand `BoundedClasses.graphCovered` for the encoded orbit quotient. -/
theorem Conductor.radicalOrder_encoded_graphCovered_modResidue_of_conductor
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
      let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
      ∀ i, lt i N ∈ theory D x → (q.enlarged.tagImage F G_enc).Occurs D x (inst2 V i w) i)
    (point : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
      (q.enlarged.tagImage F G_enc).Occurs D x y y_r) :
    BoundedClasses.graphCovered D x V N w y y_r := by
  let p := radicalOrder N L A
  let q := cyclotomicOrder L
  let k_q := r * classDenominator q.enlarged.d q.enlarged.D
  let U := regRep q.E (phi L) (primitiveCol L N)
  let k_p := classDenominator p.d p.enlarged.D
  let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
  let W := normReader p.enlarged q.enlarged ν N k_p
  let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
  let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
  have c := cL.radicalOrder_cyclicInclusion_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω
  have proj := cL.radicalOrder_encoded_selectedProjection_modResidue_of_conductor cM hL3 hM3
    hdvdN hdvdL hN hA_int hA_det hk_cop hk_mod hω hSig_ω hr1 hrL
  have ord_q := cL.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := q) ord_q
  have pres_p := OrderProgram.enlarged_presentations (p := p) c.inclusion.target
  have pres_q := OrderProgram.enlarged_presentations_at (p := q) ord_q
    (class_modulus_mul ord_qe hr1)
  have t := cL.cyclotomicOrder_modResidueTag_normTag hr1 hrL
  have hr : dvd r k_q ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (.eqRefl (r * classDenominator q.enlarged.d q.enlarged.D)))
  have hhom := c.cyclic.relativeNorm.classHom pres_p pres_q
  have cong : (q.enlarged.tagImage F G_enc).ProductCongruence D x k_q :=
    opaque_enc_congr_w109 ord_qe pres_q t hr hhom
  exact proj.graph ord_q c.inclusion.target pres_q cong rows point

/-- Swapped-coordinate variant of
`Conductor.radicalOrder_encoded_graphCovered_modResidue_of_conductor`. -/
theorem Conductor.radicalOrder_encoded_graphCovered_swap_modResidue_of_conductor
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
      let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
      ∀ i, lt i N ∈ theory D x → (q.enlarged.tagImage F G_enc).Occurs D x i (inst2 V i w))
    (point : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
      (q.enlarged.tagImage F G_enc).Occurs D x y_r y) :
    BoundedClasses.graphCovered D x V N w y y_r := by
  let p := radicalOrder N L A
  let q := cyclotomicOrder L
  let k_q := r * classDenominator q.enlarged.d q.enlarged.D
  let U := regRep q.E (phi L) (primitiveCol L N)
  let k_p := classDenominator p.d p.enlarged.D
  let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
  let W := normReader p.enlarged q.enlarged ν N k_p
  let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
  let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
  have c := cL.radicalOrder_cyclicInclusion_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω
  have proj := cL.radicalOrder_encoded_selectedProjection_modResidue_of_conductor cM hL3 hM3
    hdvdN hdvdL hN hA_int hA_det hk_cop hk_mod hω hSig_ω hr1 hrL
  have ord_q := cL.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := q) ord_q
  have pres_p := OrderProgram.enlarged_presentations (p := p) c.inclusion.target
  have pres_q := OrderProgram.enlarged_presentations_at (p := q) ord_q
    (class_modulus_mul ord_qe hr1)
  have t := cL.cyclotomicOrder_modResidueTag_normTag hr1 hrL
  have hr : dvd r k_q ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (.eqRefl (r * classDenominator q.enlarged.d q.enlarged.D)))
  have hhom := c.cyclic.relativeNorm.classHom pres_p pres_q
  have cong : (q.enlarged.tagImage F G_enc).ProductCongruence D x k_q :=
    opaque_enc_congr_w109 ord_qe pres_q t hr hhom
  exact proj.graph_swap ord_q c.inclusion.target pres_q cong rows point

/-- Unconditional principal `Occurs` witness `(rem one r, zero)` for any radicand `A`. -/
theorem Conductor.radicalOrder_encoded_occurs_principal
    {D : PRAModel} {x : D.V} {N L A r : PTm 1}
    (cL : Conductor D x L)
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
    let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
    (q.enlarged.tagImage F G_enc).Occurs D x (rem one r) zero := by
  intro p q k_q U k_p ν W F G_enc
  have ord_q := cL.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := q) ord_q
  have pres_q := OrderProgram.enlarged_presentations_at (p := q) ord_q
    (class_modulus_mul ord_qe hr1)
  have t := cL.cyclotomicOrder_modResidueTag_normTag hr1 hrL
  have hr : dvd r k_q ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (.eqRefl (r * classDenominator q.enlarged.d q.enlarged.D)))
  have ho : fullIdeal q.enlarged.E (identityMat q.enlarged.d) q.enlarged.d ∈ theory D x :=
    ipra_fact [ord_qe] => order_ideal ord_qe
  have hcop1 : (gcd r (weight (identityMat q.enlarged.d) q.enlarged.d) ≐ one) ∈ theory D x :=
    of_derivation .nil ((Gcd.congrGcd (.eqRefl r) (RationalCosetCode.weight_id q.enlarged.d)).eqTrans
      (DiophantineNumberTheory.Coprime.coprime_one r))
  have hF := t.index pres_q ord_qe hr ho hcop1
  rw [inst2_modResidueTag] at hF
  have hlive : (q.enlarged.tagImage F G_enc).Live D x q.enlarged.principal :=
    ClassImage.principal_live (b := q.enlarged.tagImage F G_enc) ord_qe
  refine ⟨q.enlarged.principal, hlive, ?_, ?_⟩
  · change (rem one r ≐ inst2 F q.enlarged.principal (var 0)) ∈ theory D x
    exact ipra_fact [hF] =>
      ((congrAp2 remF (RationalCosetCode.weight_id q.enlarged.d) (.eqRefl r)).eqSymm).eqTrans hF.eqSymm
  · change (zero ≐ inst2 G_enc q.enlarged.principal (var 0)) ∈ theory D x
    rw [ClassImage.encoder_at]
    exact ipra_fact [ord_qe] =>
      (ClassImage.label_principal (b := orbitQuotient p.enlarged q.enlarged W k_q) ord_qe).eqSymm

/-- Full-ideal `Occurs` witness for any radicand `A`. -/
theorem Conductor.radicalOrder_encoded_occurs_of_fullIdeal
    {D : PRAModel} {x : D.V} {N L A r B : PTm 1}
    (cL : Conductor D x L)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (hB : fullIdeal (cyclotomicOrder L).enlarged.E B (cyclotomicOrder L).enlarged.d ∈ theory D x)
    (hcopB : (gcd r (weight B (cyclotomicOrder L).enlarged.d) ≐ one) ∈ theory D x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
    (q.enlarged.tagImage F G_enc).Occurs D x
      (rem (weight B q.enlarged.d) r)
      ((orbitQuotient p.enlarged q.enlarged W k_q).label
        (classIndex q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D B)) := by
  intro p q k_q U k_p ν W F G_enc
  have ord_q := cL.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := q) ord_q
  have pres_q := OrderProgram.enlarged_presentations_at (p := q) ord_q
    (class_modulus_mul ord_qe hr1)
  have t := cL.cyclotomicOrder_modResidueTag_normTag hr1 hrL
  have hr : dvd r k_q ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (.eqRefl (r * classDenominator q.enlarged.d q.enlarged.D)))
  have hF := t.index pres_q ord_qe hr hB hcopB
  rw [inst2_modResidueTag] at hF
  have hlive : (q.enlarged.tagImage F G_enc).Live D x
      (classIndex q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D B) :=
    ipra_fact [ord_qe, hB] => (class_list ord_qe hB).andE₂.andE₁
  refine ⟨classIndex q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D B, hlive, ?_, ?_⟩
  · exact ipra_fact [hF] => hF.eqSymm
  · change ((orbitQuotient p.enlarged q.enlarged W k_q).label
        (classIndex q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D B) ≐
      inst2 G_enc (classIndex q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D B) (var 0)) ∈ theory D x
    rw [ClassImage.encoder_at]
    exact of_derivation .nil (.eqRefl _)

/-- Coset-representative `Occurs` witness for any radicand `A` over `(cL, cM)`. -/
theorem Conductor.radicalOrder_encoded_occurs_coset_rep_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k r i : PTm 1}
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
    (hi : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      lt i (orbitQuotient p.enlarged q.enlarged W k_q).card ∈ theory D x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let Q := orbitQuotient p.enlarged q.enlarged W k_q
    (q.enlarged.tagImage F Q.encoder).Occurs D x (inst2 F (inst2 Q.decoder i (var 0)) (var 0)) i := by
  intro p q k_q U k_p ν W F Q
  have c := cL.radicalOrder_cyclicInclusion_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω
  have ord_q := cL.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := q) ord_q
  have pres_p := OrderProgram.enlarged_presentations (p := p) c.inclusion.target
  have pres_q := OrderProgram.enlarged_presentations_at (p := q) ord_q
    (class_modulus_mul ord_qe hr1)
  have hhom := c.cyclic.relativeNorm.classHom pres_p pres_q
  obtain ⟨hact, hlab⟩ := hhom.representative hi
  refine ⟨inst2 Q.decoder i (var 0), hact, of_derivation .nil (.eqRefl _), ?_⟩
  change (i ≐ inst2 Q.encoder (inst2 Q.decoder i (var 0)) (var 0)) ∈ theory D x
  rw [ClassImage.encoder_at]
  exact ipra_fact [hlab] => hlab.eqSymm

end GeneralConductorEncodedOrbitQuotient

-- ============================================================================
-- Section 2: Locked coset-graph characterization and automatic decoder rows
-- ============================================================================

section LockedCosetGraphCharacterizationAndAutomaticRows

/-- Exact `Occurs` iff characterization whenever equal `orbitReader` values force
equal `F`-values on active classes of `(cyclotomicOrder L).enlarged`. -/
theorem Conductor.radicalOrder_encoded_occurs_iff_of_locked
    {D : PRAModel} {x : D.V} {N L M A ω k r y i : PTm 1}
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
    (hlock : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G := orbitReader p.enlarged q.enlarged W k_q
      ∀ {a b : PTm 1}, q.enlarged.Active D x a → q.enlarged.Active D x b →
        (inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory D x →
        (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory D x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let Q := orbitQuotient p.enlarged q.enlarged W k_q
    (q.enlarged.tagImage F Q.encoder).Occurs D x y i ↔
      lt i Q.card ∈ theory D x ∧ (y ≐ inst2 F (inst2 Q.decoder i (var 0)) (var 0)) ∈ theory D x := by
  intro p q k_q U k_p ν W F Q
  have c := cL.radicalOrder_cyclicInclusion_of_conductor cM hL3 hM3 hdvdN hdvdL hN
    hA_int hA_det hk_cop hk_mod hω hSig_ω
  have ord_q := cL.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := q) ord_q
  have pres_p := OrderProgram.enlarged_presentations (p := p) c.inclusion.target
  have pres_q := OrderProgram.enlarged_presentations_at (p := q) ord_q
    (class_modulus_mul ord_qe hr1)
  have hhom := c.cyclic.relativeNorm.classHom pres_p pres_q
  exact opaque_enc_occurs_iff_w109 ord_qe hhom hlock

/-- Exact `Occurs` iff characterization under unimodular Lagrange separability. -/
theorem Conductor.radicalOrder_encoded_unimodular_occurs_iff_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k r y i : PTm 1}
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
      (N * phi L) one ∈ theory D x)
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
    let Q := orbitQuotient p.enlarged q.enlarged W k_q
    (q.enlarged.tagImage F Q.encoder).Occurs D x y i ↔
      lt i Q.card ∈ theory D x ∧ (y ≐ inst2 F (inst2 Q.decoder i (var 0)) (var 0)) ∈ theory D x := by
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  exact cL.radicalOrder_encoded_occurs_iff_of_locked cM hL3 hM3 hdvdN hdvdL hN1
    hA_int hA_det hk_cop hk_mod hω hSig_ω hr1 fun ha hb hG =>
      (cL.radicalOrder_unimodular_orbit_locks_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN2
        hA_int hA_det hk_cop hk_mod hω hSig_ω iinv hr1 hrL ha hb).2 hG

/-- Exact `Occurs` iff characterization under coprime-auxiliary Lagrange separability. -/
theorem Conductor.radicalOrder_encoded_coprime_occurs_iff_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k α₂ δ₂ q₂ r y i : PTm 1}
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
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory D x)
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
    let Q := orbitQuotient p.enlarged q.enlarged W k_q
    (q.enlarged.tagImage F Q.encoder).Occurs D x y i ↔
      lt i Q.card ∈ theory D x ∧ (y ≐ inst2 F (inst2 Q.decoder i (var 0)) (var 0)) ∈ theory D x := by
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  exact cL.radicalOrder_encoded_occurs_iff_of_locked cM hL3 hM3 hdvdN hdvdL hN1
    hA_int hA_det hk_cop hk_mod hω hSig_ω hr1 fun ha hb hG =>
      (cL.radicalOrder_coprime_orbit_locks_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN2
        hA_int hA_det hk_cop hk_mod hω hSig_ω hq₂ hcop iα₂ iδ₂ hval₂ hr1 hrL ha hb).2 hG

/-- Automatic `graphCovered` under unimodular Lagrange separability when `V` matches
the residue tag `F` evaluated on each decoded coset representative `Q.decoder i`. -/
theorem Conductor.radicalOrder_encoded_unimodular_graphCovered_of_decoder_rows
    {D : PRAModel} {x : D.V} {N L M A ω k r w y y_r : PTm 1} {V : PTm 2}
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
      (N * phi L) one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (hcard : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      ((orbitQuotient p.enlarged q.enlarged W k_q).card ≐ N) ∈ theory D x)
    (hrows : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let Q := orbitQuotient p.enlarged q.enlarged W k_q
      ∀ i, lt i N ∈ theory D x → (inst2 V i w ≐ inst2 F (inst2 Q.decoder i (var 0)) (var 0)) ∈ theory D x)
    (hy_lt : lt y_r N ∈ theory D x)
    (hy_eq : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let Q := orbitQuotient p.enlarged q.enlarged W k_q
      (y ≐ inst2 F (inst2 Q.decoder y_r (var 0)) (var 0)) ∈ theory D x) :
    BoundedClasses.graphCovered D x V N w y y_r := by
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  refine cL.radicalOrder_encoded_graphCovered_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    hA_int hA_det hk_cop hk_mod hω hSig_ω hr1 hrL (fun i hi => ?_) ?_
  · refine (cL.radicalOrder_encoded_unimodular_occurs_iff_of_conductor cM hL3 hM3 hdvdN hdvdL hN2
      hA_int hA_det hk_cop hk_mod hω hSig_ω iinv hr1 hrL).mpr ⟨?_, hrows i hi⟩
    exact ipra_fact [hcard, hi] => le_congr (.eqRefl (succ i)) hcard.eqSymm hi
  · refine (cL.radicalOrder_encoded_unimodular_occurs_iff_of_conductor cM hL3 hM3 hdvdN hdvdL hN2
      hA_int hA_det hk_cop hk_mod hω hSig_ω iinv hr1 hrL).mpr ⟨?_, hy_eq⟩
    exact ipra_fact [hcard, hy_lt] => le_congr (.eqRefl (succ y_r)) hcard.eqSymm hy_lt

/-- Automatic `graphCovered` under coprime-auxiliary Lagrange separability when `V` matches
the residue tag `F` evaluated on each decoded coset representative `Q.decoder i`. -/
theorem Conductor.radicalOrder_encoded_coprime_graphCovered_of_decoder_rows
    {D : PRAModel} {x : D.V} {N L M A ω k α₂ δ₂ q₂ r w y y_r : PTm 1} {V : PTm 2}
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
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (hcard : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      ((orbitQuotient p.enlarged q.enlarged W k_q).card ≐ N) ∈ theory D x)
    (hrows : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let Q := orbitQuotient p.enlarged q.enlarged W k_q
      ∀ i, lt i N ∈ theory D x → (inst2 V i w ≐ inst2 F (inst2 Q.decoder i (var 0)) (var 0)) ∈ theory D x)
    (hy_lt : lt y_r N ∈ theory D x)
    (hy_eq : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let Q := orbitQuotient p.enlarged q.enlarged W k_q
      (y ≐ inst2 F (inst2 Q.decoder y_r (var 0)) (var 0)) ∈ theory D x) :
    BoundedClasses.graphCovered D x V N w y y_r := by
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  refine cL.radicalOrder_encoded_graphCovered_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    hA_int hA_det hk_cop hk_mod hω hSig_ω hr1 hrL (fun i hi => ?_) ?_
  · refine (cL.radicalOrder_encoded_coprime_occurs_iff_of_conductor cM hL3 hM3 hdvdN hdvdL hN2
      hA_int hA_det hk_cop hk_mod hω hSig_ω hq₂ hcop iα₂ iδ₂ hval₂ hr1 hrL).mpr ⟨?_, hrows i hi⟩
    exact ipra_fact [hcard, hi] => le_congr (.eqRefl (succ i)) hcard.eqSymm hi
  · refine (cL.radicalOrder_encoded_coprime_occurs_iff_of_conductor cM hL3 hM3 hdvdN hdvdL hN2
      hA_int hA_det hk_cop hk_mod hω hSig_ω hq₂ hcop iα₂ iδ₂ hval₂ hr1 hrL).mpr ⟨?_, hy_eq⟩
    exact ipra_fact [hcard, hy_lt] => le_congr (.eqRefl (succ y_r)) hcard.eqSymm hy_lt

/-- Direct Voronoi `graphTests` theorem under unimodular Lagrange separability and
decoder-matched rows. -/
theorem Conductor.radicalOrder_encoded_unimodular_voronoi_graphTests_of_decoder_rows
    {D : PRAModel} {x : D.V} {N L M A ω k r M_v v a w : PTm 1} {V G_v : PTm 2} (F_v : ZB)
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
      (N * phi L) one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (hcard : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      ((orbitQuotient p.enlarged q.enlarged W k_q).card ≐ N) ∈ theory D x)
    (hrows : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let Q := orbitQuotient p.enlarged q.enlarged W k_q
      ∀ i, lt i N ∈ theory D x → (inst2 V i w ≐ inst2 F (inst2 Q.decoder i (var 0)) (var 0)) ∈ theory D x)
    (hpoints : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let Q := orbitQuotient p.enlarged q.enlarged W k_q
      ∀ j, lt j M_v ∈ theory D x → (gcd j M_v ≐ one) ∈ theory D x →
        (inst2 G_v j a ≐
          inst2 F (inst2 Q.decoder (rem (representative N (F_v.val j v)) N) (var 0)) (var 0)) ∈ theory D x) :
    Voronoi.graphTests V G_v F_v M_v N v a w ∈ theory D x :=
  Voronoi.graphTests_of_cover F_v fun j hj hunit =>
    cL.radicalOrder_encoded_unimodular_graphCovered_of_decoder_rows cM hL3 hM3 hdvdN hdvdL hN2
      hA_int hA_det hk_cop hk_mod hω hSig_ω iinv hr1 hrL hcard hrows
      (ipra_fact [hN2] =>
        (div_mod_at (x := representative N (F_v.val j v))
          (Common.pos_of_one_le (le_trans Common.one_le_two hN2))).andE₂)
      (hpoints j hj hunit)

/-- Direct Voronoi `graphTests` theorem under coprime-auxiliary Lagrange separability and
decoder-matched rows. -/
theorem Conductor.radicalOrder_encoded_coprime_voronoi_graphTests_of_decoder_rows
    {D : PRAModel} {x : D.V} {N L M A ω k α₂ δ₂ q₂ r M_v v a w : PTm 1} {V G_v : PTm 2} (F_v : ZB)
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
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (hcard : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      ((orbitQuotient p.enlarged q.enlarged W k_q).card ≐ N) ∈ theory D x)
    (hrows : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let Q := orbitQuotient p.enlarged q.enlarged W k_q
      ∀ i, lt i N ∈ theory D x → (inst2 V i w ≐ inst2 F (inst2 Q.decoder i (var 0)) (var 0)) ∈ theory D x)
    (hpoints : let p := radicalOrder N L A
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let Q := orbitQuotient p.enlarged q.enlarged W k_q
      ∀ j, lt j M_v ∈ theory D x → (gcd j M_v ≐ one) ∈ theory D x →
        (inst2 G_v j a ≐
          inst2 F (inst2 Q.decoder (rem (representative N (F_v.val j v)) N) (var 0)) (var 0)) ∈ theory D x) :
    Voronoi.graphTests V G_v F_v M_v N v a w ∈ theory D x :=
  Voronoi.graphTests_of_cover F_v fun j hj hunit =>
    cL.radicalOrder_encoded_coprime_graphCovered_of_decoder_rows cM hL3 hM3 hdvdN hdvdL hN2
      hA_int hA_det hk_cop hk_mod hω hSig_ω hq₂ hcop iα₂ iδ₂ hval₂ hr1 hrL hcard hrows
      (ipra_fact [hN2] =>
        (div_mod_at (x := representative N (F_v.val j v))
          (Common.pos_of_one_le (le_trans Common.one_le_two hN2))).andE₂)
      (hpoints j hj hunit)

end LockedCosetGraphCharacterizationAndAutomaticRows

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
