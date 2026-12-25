import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PureCyclotomicAutomaticAutomorphism
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiGraphCover
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagPullback

/-! # Arbitrary-divisor pure-cyclotomic radical orders, encoded orbit-quotient graphs, and Voronoi cover bridge

Builds directly on `PureCyclotomicAutomaticAutomorphism` and `VoronoiGraphCover`
(zero `GRH/` direct or transitive imports):

1. **Section 1 (`ConductorMultiplicationClosure`)**:
   - `Conductor.mul_chain`: multiplying a `Conductor D x K` by any odd `Chain D x N₀ t`
     gives `Conductor D x (K * N₀)`.
   - `Conductor.mul`: `Conductor D x K → Conductor D x L → Conductor D x (K * L)`.
   - `Conductor.sq`: `Conductor D x L → Conductor D x (L * L)`.

2. **Section 2 (`ArbitraryDivisorPureCyclotomicRadicalOrder`)**:
   Using `M := L * L` (`cM := cL.sq`) and `k := pureCyclotomicAutoIndex L N b`,
   eliminates `prime p`, `cM`, `k`, `ω`, and `hA_*` for **arbitrary divisors** `N ∣ L` (`2 ≤ N`):
   - `Conductor.divisor_pureCyclotomic_radicalOrder_orderData`
   - `Conductor.divisor_pureCyclotomic_radicalOrder_cyclicInclusion`
   - `Conductor.divisor_pureCyclotomic_radicalOrder_eulerProjection_modResidue`
   - `Conductor.divisor_pureCyclotomic_radicalOrder_selectedProjection_modResidue`
   - `Conductor.divisor_pureCyclotomic_radicalOrder_tagImage_card_le_modResidue`
   - `Conductor.divisor_pureCyclotomic_radicalOrder_maximalCyclicQuotient_card_le`
   - `Conductor.divisor_pureCyclotomic_radicalOrder_maximalCyclicQuotient_card_eq_unimodular`
   - `Conductor.divisor_pureCyclotomic_radicalOrder_maximalCyclicQuotient_card_eq_coprime`
   - `Conductor.divisor_pureCyclotomic_radicalOrder_unimodular_orbit_locks_modResidue`
   - `Conductor.divisor_pureCyclotomic_radicalOrder_coprime_orbit_locks_modResidue`

3. **Section 3 (`EncodedOrbitQuotientOccursAndVoronoiBridge`)**:
   Replaces the raw minimum-address reader `orbitReader p.enlarged q.enlarged W k_q`
   with the **consecutive coset encoder** `G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder`,
   whose outputs lie in `{0, …, card - 1}` as required by `SelectedProjection.graph`:
   - `Conductor.divisor_pureCyclotomic_encoded_selectedProjection_modResidue`
   - `Conductor.divisor_pureCyclotomic_encoded_tagImage_card_le_modResidue`
   - `Conductor.divisor_pureCyclotomic_encoded_graphCovered_modResidue`
   - `Conductor.divisor_pureCyclotomic_encoded_graphCovered_swap_modResidue`
   - `Conductor.divisor_pureCyclotomic_encoded_occurs_principal`
   - `Conductor.divisor_pureCyclotomic_encoded_occurs_of_fullIdeal`
   - `Conductor.divisor_pureCyclotomic_encoded_occurs_coset_rep`
   - `Conductor.divisor_pureCyclotomic_encoded_occurs_coset_rep_of_card_eq`
   - `Conductor.divisor_pureCyclotomic_voronoi_graphTests_of_encoded_occurs`
   - `Conductor.divisor_pureCyclotomic_voronoi_graphTests_swap_of_encoded_occurs`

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
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (determinant_congr_matEq identityMat matEq matMul)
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
-- Local helpers
-- ============================================================================

private theorem lt_of_two_add_le_w108 {n : ℕ} {Γ : List (Fm PTm n)} {B m : PTm n}
    (h : Γ ⊢[PRAAx] le (two + B) m) : Γ ⊢[PRAAx] lt B m := by
  have h1 : Γ ⊢[PRAAx] le (succ B) (two + B) := by
    have : Γ ⊢[PRAAx] two + B ≐ succ (succ B) := by
      change Γ ⊢[PRAAx] num 2 + B ≐ succ (succ B)
      ipra_ring
    exact le_congr (.eqRefl (succ B)) this.eqSymm (le_succ_self (succ B))
  exact le_trans h1 h

private theorem rem_one_eq_one_w108 {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n}
    (hd : Γ ⊢[PRAAx] le two d) : Γ ⊢[PRAAx] rem one d ≐ one := by
  have hpos : Γ ⊢[PRAAx] d ≐ succ (pred d) :=
    Common.pos_of_one_le (le_trans Common.one_le_two hd)
  exact (Division.div_mod_of_lt hpos hd).andE₂

private theorem rem_eq_one_of_dvd_w108 {n : ℕ} {Γ : List (Fm PTm n)} {m r L : PTm n}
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

private theorem coprime_of_rem_eq_one_w108 {n : ℕ} {Γ : List (Fm PTm n)} {r m : PTm n}
    (hr1 : Γ ⊢[PRAAx] le one r) (hm1 : Γ ⊢[PRAAx] le one m)
    (hrem : Γ ⊢[PRAAx] rem m r ≐ rem one r) :
    Γ ⊢[PRAAx] gcd r m ≐ one := by
  refine .orE (zero_or_succ (gcd r m)) ?_ ?_
  · let Δ := (gcd r m ≐ zero) :: Γ
    exact .botE _ (succ_ne_zero ((Common.pos_of_one_le hr1.wk).eqSymm.eqTrans
      (gcd_eq_zero (a := r) (b := m) Prf.hyp0)))
  · let Δ := (gcd r m ≐ succ (pred (gcd r m))) :: Γ
    have hd := gcd_dvd_at (Γ := Δ) (a := r) (b := m) Prf.hyp0
    have hrem_g := rem_eq_one_of_dvd_w108 hd.andE₁ hrem.wk
    have hfm := factor_of_dvd hd.andE₂
    have hrem_m0 : Δ ⊢[PRAAx] rem m (gcd r m) ≐ zero :=
      (congrAp2 remF (hfm.eqTrans (zero_add _).eqSymm) (.eqRefl (gcd r m))).eqTrans
        ((Division.rem_add_mul zero (gcd r m) (quo m (gcd r m))).eqTrans (rem_zero _))
    have hd1 : Δ ⊢[PRAAx] dvd (gcd r m) one :=
      hrem_g.eqSymm.eqTrans hrem_m0
    have _ := hm1
    exact le_antisymm (dvd_le_of_pos hd1 (Common.pos_of_one_le (le_refl one)))
      (le_congr (.eqRefl one) Prf.hyp0.eqSymm (by ipra_le!))

-- ============================================================================
-- Section 1: Multiplicative closure of `Conductor`
-- ============================================================================

section ConductorMultiplicationClosure

/-- Multiplying a `Conductor D x K` by any odd prime-power `Chain D x N₀ t`
yields `Conductor D x (K * N₀)`. -/
theorem Conductor.mul_chain {D : PRAModel} {x : D.V} {K N₀ t : PTm 1}
    (base : Conductor D x K) (chain : Chain D x N₀ t) :
    Conductor D x (K * N₀) := by
  induction chain generalizing K with
  | start _ =>
    exact base.congr (of_derivation .nil (Common.mul_one_right K).eqSymm)
  | @adjoin M₀ _ p _ e hp _ _ ih =>
    have step : Conductor D x ((K * pw p (succ e)) * M₀) := ih (base.mul_power (succ e) hp)
    exact step.congr (of_derivation .nil (by ipra_ring))

/-- Conductors are closed under multiplication: `Conductor D x K → Conductor D x L → Conductor D x (K * L)`. -/
theorem Conductor.mul {D : PRAModel} {x : D.V} {K L : PTm 1}
    (cK : Conductor D x K) (cL : Conductor D x L) :
    Conductor D x (K * L) := by
  obtain ⟨a, N₀, t, chain, _, eqL⟩ := cL
  have h2 : Primes.prime (two : PTm 1) ∈ theory D x :=
    of_derivation .nil LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.prime_two
  have step : Conductor D x ((K * pw two (succ (succ a))) * N₀) :=
    (cK.mul_power (succ (succ a)) h2).mul_chain chain
  exact step.congr (ipra_fact [eqL] => (mul_assoc K (pw two (succ (succ a))) N₀).eqTrans
    (congrMul (.eqRefl K) eqL))

/-- Squaring a conductor preserves `Conductor`: `Conductor D x L → Conductor D x (L * L)`. -/
theorem Conductor.sq {D : PRAModel} {x : D.V} {L : PTm 1}
    (cL : Conductor D x L) : Conductor D x (L * L) :=
  cL.mul cL

end ConductorMultiplicationClosure

-- ============================================================================
-- Section 2: Arbitrary-divisor single-conductor pure-cyclotomic theorems
-- ============================================================================

section ArbitraryDivisorPureCyclotomicRadicalOrder

private theorem divisor_setup {D : PRAModel} {x : D.V} {L N b : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x) :
    let M := L * L
    let k := pureCyclotomicAutoIndex L N b
    Conductor D x M ∧
    le (succ two) M ∈ theory D x ∧
    le one N ∈ theory D x ∧
    dvd (N * L) M ∈ theory D x ∧
    dvd L M ∈ theory D x ∧
    (gcd k M ≐ one) ∈ theory D x ∧
    (rem k L ≐ rem one L) ∈ theory D x ∧
    (rem (quo k L * b) N ≐ rem one N) ∈ theory D x := by
  intro M k
  have cM : Conductor D x M := cL.sq
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hL1 : le one L ∈ theory D x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hL2 : le two L ∈ theory D x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le two (succ two)) hL3
  have hM3 : le (succ two) M ∈ theory D x :=
    ipra_fact [hL1, hL3] => le_congr (one_mul (succ two)) (.eqRefl M) (Common.mul_le_mul hL1 hL3)
  have hdvdNL : dvd (N * L) M ∈ theory D x := by
    ipra_derive [hdvdN]
    have hfac := factor_of_dvd hdvdN
    exact dvd_of_multiple (k := quo L N)
      ((congrMul hfac (.eqRefl L)).eqTrans (by ipra_ring))
  have hdvdL : dvd L M ∈ theory D x := of_derivation .nil (dvd_of_multiple (.eqRefl (L * L)))
  have hk_cop : (gcd k M ≐ one) ∈ theory D x := by
    ipra_derive []
    exact (Gcd.congrGcd (.eqRefl k) (Common.pw_two L).eqSymm).eqTrans
      (coprime_pow_right two (pureCyclotomicAutoIndex_coprime_L L N b))
  have hk_modL : (rem k L ≐ rem one L) ∈ theory D x :=
    of_derivation .nil (pureCyclotomicAutoIndex_rem_L L N b)
  have hk_quoN : (rem (quo k L * b) N ≐ rem one N) ∈ theory D x :=
    ipra_fact [hL2, hN2, hb1, hcop] => pureCyclotomicAutoIndex_quo_rem_N hL2 hN2 hb1 hcop
  exact ⟨cM, hM3, hN1, hdvdNL, hdvdL, hk_cop, hk_modL, hk_quoN⟩

/-- Single-conductor `orderData` for arbitrary divisor `N ∣ L` (`2 ≤ N`). -/
theorem Conductor.divisor_pureCyclotomic_radicalOrder_orderData
    {D : PRAModel} {x : D.V} {L N b : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x) :
    let A := pureCyclotomicRadicand L b
    orderData (radicalOrder N L A).E (radicalOrder N L A).e (N * phi L)
      (radicalOrder N L A).D ∈ theory D x := by
  obtain ⟨cM, hM3, _, hdvdNL, _, hk_cop, hk_modL, hk_quoN⟩ :=
    divisor_setup cL hL3 hN2 hdvdN hb1 hcop
  exact cL.pureCyclotomic_radicalOrder_orderData cM hL3 hM3 hN2 hdvdN hdvdNL hb
    hk_cop hk_modL hk_quoN

/-- Single-conductor `CyclicInclusion` for arbitrary divisor `N ∣ L` (`2 ≤ N`). -/
theorem Conductor.divisor_pureCyclotomic_radicalOrder_cyclicInclusion
    {D : PRAModel} {x : D.V} {L N b : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x) :
    let ord := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    CyclicInclusion D x ord q (blockPowerAction U N (phi L)) (projection N (phi L))
      (inclusion N (phi L)) N := by
  obtain ⟨cM, hM3, _, hdvdNL, _, hk_cop, hk_modL, hk_quoN⟩ :=
    divisor_setup cL hL3 hN2 hdvdN hb1 hcop
  exact cL.pureCyclotomic_radicalOrder_cyclicInclusion cM hL3 hM3 hN2 hdvdN hdvdNL hb
    hk_cop hk_modL hk_quoN

/-- Single-conductor `EulerProjection` at `F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`)
for arbitrary divisor `N ∣ L` (`2 ≤ N`). -/
theorem Conductor.divisor_pureCyclotomic_radicalOrder_eulerProjection_modResidue
    {D : PRAModel} {x : D.V} {L N b r : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x) :
    let ord := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator ord.d ord.enlarged.D
    let ν := cyclicReader ord q (transportMatrix ord ord (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader ord.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader ord.enlarged q.enlarged W k_q
    q.EulerProjection ord D x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) L N := by
  obtain ⟨cM, hM3, hN1, hdvdNL, hdvdL, hk_cop, hk_modL, hk_quoN⟩ :=
    divisor_setup cL hL3 hN2 hdvdN hb1 hcop
  exact cL.radicalOrder_eulerProjection_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)
    hr1 hrL

/-- Single-conductor `SelectedProjection` at `F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`)
for arbitrary divisor `N ∣ L` (`2 ≤ N`). -/
theorem Conductor.divisor_pureCyclotomic_radicalOrder_selectedProjection_modResidue
    {D : PRAModel} {x : D.V} {L N b r : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x) :
    let ord := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator ord.d ord.enlarged.D
    let ν := cyclicReader ord q (transportMatrix ord ord (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader ord.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader ord.enlarged q.enlarged W k_q
    q.SelectedProjection ord D x F G L N := by
  obtain ⟨cM, hM3, _, hdvdNL, _, hk_cop, hk_modL, hk_quoN⟩ :=
    divisor_setup cL hL3 hN2 hdvdN hb1 hcop
  exact cL.pureCyclotomic_radicalOrder_selectedProjection_modResidue cM hL3 hM3 hN2 hdvdN hdvdNL hb
    hk_cop hk_modL hk_quoN hr1 hrL

/-- Single-conductor tag-image cardinality upper bound `card ≤ N` for arbitrary divisor `N ∣ L` (`2 ≤ N`). -/
theorem Conductor.divisor_pureCyclotomic_radicalOrder_tagImage_card_le_modResidue
    {D : PRAModel} {x : D.V} {L N b r : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x) :
    let ord := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator ord.d ord.enlarged.D
    let ν := cyclicReader ord q (transportMatrix ord ord (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader ord.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader ord.enlarged q.enlarged W k_q
    le (q.enlarged.tagImage F G).card N ∈ theory D x := by
  obtain ⟨cM, hM3, hN1, hdvdNL, hdvdL, hk_cop, hk_modL, hk_quoN⟩ :=
    divisor_setup cL hL3 hN2 hdvdN hb1 hcop
  exact cL.radicalOrder_tagImage_card_le_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)
    hr1 hrL

/-- Single-conductor upper bound `(maximalCyclicQuotient ...).card ≤ N` for arbitrary divisor `N ∣ L`. -/
theorem Conductor.divisor_pureCyclotomic_radicalOrder_maximalCyclicQuotient_card_le
    {D : PRAModel} {x : D.V} {L N b : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x) :
    let p := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    le (maximalCyclicQuotient p q (blockPowerAction U N (phi L)) (projection N (phi L)) N).card N
      ∈ theory D x := by
  obtain ⟨cM, hM3, hN1, hdvdNL, hdvdL, hk_cop, hk_modL, hk_quoN⟩ :=
    divisor_setup cL hL3 hN2 hdvdN hb1 hcop
  exact cL.radicalOrder_maximalCyclicQuotient_card_le_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)

/-- Single-conductor exact cardinality `(maximalCyclicQuotient ...).card ≐ N`
from an integral `kummerLagrangeInv` witness for arbitrary divisor `N ∣ L`. -/
theorem Conductor.divisor_pureCyclotomic_radicalOrder_maximalCyclicQuotient_card_eq_unimodular
    {D : PRAModel} {x : D.V} {L N b : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
    (iinv : integerRect (kummerLagrangeInv (op L (pureCyclotomicRadicand L b))
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L))
      (N * phi L) one ∈ theory D x) :
    let p := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    ((maximalCyclicQuotient p q (blockPowerAction U N (phi L)) (projection N (phi L)) N).card ≐ N)
      ∈ theory D x := by
  obtain ⟨cM, hM3, hN1, hdvdNL, hdvdL, hk_cop, hk_modL, hk_quoN⟩ :=
    divisor_setup cL hL3 hN2 hdvdN hb1 hcop
  exact cL.radicalOrder_maximalCyclicQuotient_card_eq_unimodular_of_conductor cM hL3 hM3 hdvdN hdvdL hN2
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)
    iinv

/-- Single-conductor exact cardinality `(maximalCyclicQuotient ...).card ≐ N`
from a coprime auxiliary Lagrange witness `(α₂, δ₂, q₂)` for arbitrary divisor `N ∣ L`. -/
theorem Conductor.divisor_pureCyclotomic_radicalOrder_maximalCyclicQuotient_card_eq_coprime
    {D : PRAModel} {x : D.V} {L N b α₂ δ₂ q₂ : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
    (hq₂ : le one q₂ ∈ theory D x)
    (hcop_q₂ : (gcd (kummerLagrangeScale (op L (pureCyclotomicRadicand L b))
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L)) q₂ ≐ one)
      ∈ theory D x)
    (iα₂ : integerRect α₂ (N * phi L) one ∈ theory D x)
    (iδ₂ : integerRect δ₂ (N * phi L) one ∈ theory D x)
    (hval₂ : let p := radicalOrder N L (pureCyclotomicRadicand L b)
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e
          (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L))
          p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory D x) :
    let p := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    ((maximalCyclicQuotient p q (blockPowerAction U N (phi L)) (projection N (phi L)) N).card ≐ N)
      ∈ theory D x := by
  obtain ⟨cM, hM3, hN1, hdvdNL, hdvdL, hk_cop, hk_modL, hk_quoN⟩ :=
    divisor_setup cL hL3 hN2 hdvdN hb1 hcop
  exact cL.radicalOrder_maximalCyclicQuotient_card_eq_coprime_of_conductor cM hL3 hM3 hdvdN hdvdL hN2
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)
    hq₂ hcop_q₂ iα₂ iδ₂ hval₂

/-- Single-conductor unimodular residue-tag orbit locking for arbitrary divisor `N ∣ L`. -/
theorem Conductor.divisor_pureCyclotomic_radicalOrder_unimodular_orbit_locks_modResidue
    {D : PRAModel} {x : D.V} {L N b r a u : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
    (iinv : integerRect (kummerLagrangeInv (op L (pureCyclotomicRadicand L b))
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L))
      (N * phi L) one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (ha : (cyclotomicOrder L).enlarged.Active D x a)
    (hu : (cyclotomicOrder L).enlarged.Active D x u) :
    let p := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label u) ∈ theory D x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label u) ∈ theory D x) ∧
    ((inst2 G a (var 0) ≐ inst2 G u (var 0)) ∈ theory D x →
      (inst2 F a (var 0) ≐ inst2 F u (var 0)) ∈ theory D x) := by
  obtain ⟨cM, hM3, hN1, hdvdNL, hdvdL, hk_cop, hk_modL, hk_quoN⟩ :=
    divisor_setup cL hL3 hN2 hdvdN hb1 hcop
  exact cL.radicalOrder_unimodular_orbit_locks_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN2
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)
    iinv hr1 hrL ha hu

/-- Single-conductor coprime-auxiliary residue-tag orbit locking for arbitrary divisor `N ∣ L`. -/
theorem Conductor.divisor_pureCyclotomic_radicalOrder_coprime_orbit_locks_modResidue
    {D : PRAModel} {x : D.V} {L N b α₂ δ₂ q₂ r a u : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
    (hq₂ : le one q₂ ∈ theory D x)
    (hcop_q₂ : (gcd (kummerLagrangeScale (op L (pureCyclotomicRadicand L b))
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L)) q₂ ≐ one)
      ∈ theory D x)
    (iα₂ : integerRect α₂ (N * phi L) one ∈ theory D x)
    (iδ₂ : integerRect δ₂ (N * phi L) one ∈ theory D x)
    (hval₂ : let p := radicalOrder N L (pureCyclotomicRadicand L b)
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e
          (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L))
          p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (ha : (cyclotomicOrder L).enlarged.Active D x a)
    (hu : (cyclotomicOrder L).enlarged.Active D x u) :
    let p := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label u) ∈ theory D x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label u) ∈ theory D x) ∧
    ((inst2 G a (var 0) ≐ inst2 G u (var 0)) ∈ theory D x →
      (inst2 F a (var 0) ≐ inst2 F u (var 0)) ∈ theory D x) := by
  obtain ⟨cM, hM3, hN1, hdvdNL, hdvdL, hk_cop, hk_modL, hk_quoN⟩ :=
    divisor_setup cL hL3 hN2 hdvdN hb1 hcop
  exact cL.radicalOrder_coprime_orbit_locks_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN2
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)
    hq₂ hcop_q₂ iα₂ iδ₂ hval₂ hr1 hrL ha hu

end ArbitraryDivisorPureCyclotomicRadicalOrder

-- ============================================================================
-- Section 3: Encoded orbit-quotient graphs, `Occurs` witnesses, and Voronoi bridge
-- ============================================================================

section EncodedOrbitQuotientOccursAndVoronoiBridge

set_option maxHeartbeats 900000 in
private theorem opaque_encodedModResidue_congruence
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
private theorem opaque_encodedModResidue_zero_of_raw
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
private theorem opaque_encoded_selectedProjection_of_cyclic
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
    opaque_encodedModResidue_congruence hord_u pres_u t hr hhom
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
  exact opaque_encodedModResidue_zero_of_raw hord_v hord_u pres_u t hr hhom hkern.integral hm_pos
    hJ_full hwJ hcop hval htag

private theorem divisor_modResidue_htag_one
    {D : PRAModel} {x : D.V} {L N b r : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    {T m : PTm 1}
    (pk : PrimeKernel D x (radicalOrder N L (pureCyclotomicRadicand L b)).enlarged.E
      (radicalOrder N L (pureCyclotomicRadicand L b)).enlarged.d m T)
    (hm : Primes.prime m ∈ theory D x)
    (hdeg : (kernelDegree (radicalOrder N L (pureCyclotomicRadicand L b)).enlarged.E
      (identityMat (radicalOrder N L (pureCyclotomicRadicand L b)).enlarged.d)
      (radicalOrder N L (pureCyclotomicRadicand L b)).enlarged.d T m ≐ m) ∈ theory D x)
    (hge : le (two + L) m ∈ theory D x) :
    (gcd r m ≐ one) ∈ theory D x ∧
      (inst2 (modResidueTag r) m (var 0) ≐ inst2 (modResidueTag r) one (var 0)) ∈ theory D x := by
  let p := radicalOrder N L (pureCyclotomicRadicand L b)
  let q := cyclotomicOrder L
  have hL : le one L ∈ theory D x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hcopL := ipra_fact [hm, hL, hge] =>
    coprime_of_pos_lt_prime hm hL (lt_of_two_add_le_w108 hge)
  have hord_p := cL.divisor_pureCyclotomic_radicalOrder_orderData hL3 hN2 hdvdN hb1 hb hcop
  have ord_q := cL.cyclotomic_order
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have htab : isBlockShiftTable p.E q.E (op L (pureCyclotomicRadicand L b)) N (phi L) (N * phi L) ∈ theory D x :=
    ipra_fact [hL] => radicalOrder_isBlockShiftTable N L (pureCyclotomicRadicand L b) hL
  have cyc := cL.primitive_cycle (of_derivation .nil (dvd_refl L))
  have hremL := rem_eq_one_of_blockShift_integralCycle_unramified p q
    hord_p ord_q hN1 (of_derivation .nil (.eqRefl _)) htab hm pk hdeg hL hcopL cyc
  have hremr : (rem m r ≐ rem one r) ∈ theory D x :=
    ipra_fact [hrL, hremL] => rem_eq_one_of_dvd_w108 hrL hremL
  have hm1 : le one m ∈ theory D x := ipra_fact [hm] => le_trans Common.one_le_two hm.andE₁
  have hcopr : (gcd r m ≐ one) ∈ theory D x :=
    ipra_fact [hr1, hm1, hremr] => coprime_of_rem_eq_one_w108 hr1 hm1 hremr
  exact ⟨hcopr, by rwa [inst2_modResidueTag, inst2_modResidueTag]⟩

/-- `SelectedProjection` for the **encoded** orbit-quotient tag
`G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder` (`0, …, card - 1`). -/
theorem Conductor.divisor_pureCyclotomic_encoded_selectedProjection_modResidue
    {D : PRAModel} {x : D.V} {L N b r : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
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
    let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
    q.SelectedProjection p D x F G_enc L N := by
  intro p q k_q U k_p ν W F G_enc
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have c := cL.divisor_pureCyclotomic_radicalOrder_cyclicInclusion hL3 hN2 hdvdN hb1 hb hcop
  have orig : matEq (matMul (blockPowerAction U N (phi L)) (inclusion N (phi L)) p.d p.d q.d)
      (inclusion N (phi L)) p.d q.d ∈ theory D x :=
    ipra_fact [hN1] => blockPowerAction_firstBlock hN1 (.eqRefl (N * phi L))
  have pres_p := OrderProgram.enlarged_presentations (p := p) c.inclusion.target
  have ord_q := cL.cyclotomic_order
  have ord_qe := ipra_fact [ord_q] => OrderProgram.enlarged_data (p := q) ord_q
  have pres_q := OrderProgram.enlarged_presentations_at (p := q) ord_q
    (class_modulus_mul ord_qe hr1)
  have t := cL.cyclotomicOrder_modResidueTag_normTag hr1 hrL
  have hr : dvd r k_q ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (.eqRefl (r * classDenominator q.enlarged.d q.enlarged.D)))
  exact opaque_encoded_selectedProjection_of_cyclic c orig pres_p pres_q t hr
    (divisor_modResidue_htag_one cL hL3 hN2 hdvdN hb1 hb hcop hr1 hrL)

/-- Tag-image cardinality bound `card ≤ N` for the **encoded** orbit-quotient tag. -/
theorem Conductor.divisor_pureCyclotomic_encoded_tagImage_card_le_modResidue
    {D : PRAModel} {x : D.V} {L N b r : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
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
    let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
    le (q.enlarged.tagImage F G_enc).card N ∈ theory D x := by
  intro p q k_q U k_p ν W F G_enc
  have c := cL.divisor_pureCyclotomic_radicalOrder_cyclicInclusion hL3 hN2 hdvdN hb1 hb hcop
  have proj := cL.divisor_pureCyclotomic_encoded_selectedProjection_modResidue hL3 hN2 hdvdN hb1 hb hcop hr1 hrL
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
    opaque_encodedModResidue_congruence ord_qe pres_q t hr hhom
  exact proj.card_le ord_q c.inclusion.target pres_q cong

/-- `BoundedClasses.graphCovered` for the **encoded** orbit-quotient tag `G_enc`. -/
theorem Conductor.divisor_pureCyclotomic_encoded_graphCovered_modResidue
    {D : PRAModel} {x : D.V} {L N b r w y y_r : PTm 1} {V : PTm 2}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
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
      let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
      ∀ i, lt i N ∈ theory D x → (q.enlarged.tagImage F G_enc).Occurs D x (inst2 V i w) i)
    (point : let p := radicalOrder N L (pureCyclotomicRadicand L b)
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
  let p := radicalOrder N L (pureCyclotomicRadicand L b)
  let q := cyclotomicOrder L
  let k_q := r * classDenominator q.enlarged.d q.enlarged.D
  let U := regRep q.E (phi L) (primitiveCol L N)
  let k_p := classDenominator p.d p.enlarged.D
  let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
  let W := normReader p.enlarged q.enlarged ν N k_p
  let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
  let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
  have c := cL.divisor_pureCyclotomic_radicalOrder_cyclicInclusion hL3 hN2 hdvdN hb1 hb hcop
  have proj := cL.divisor_pureCyclotomic_encoded_selectedProjection_modResidue hL3 hN2 hdvdN hb1 hb hcop hr1 hrL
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
    opaque_encodedModResidue_congruence ord_qe pres_q t hr hhom
  exact proj.graph ord_q c.inclusion.target pres_q cong rows point

/-- Swapped-coordinate `BoundedClasses.graphCovered` for the **encoded** orbit-quotient tag `G_enc`. -/
theorem Conductor.divisor_pureCyclotomic_encoded_graphCovered_swap_modResidue
    {D : PRAModel} {x : D.V} {L N b r w y y_r : PTm 1} {V : PTm 2}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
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
      let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
      ∀ i, lt i N ∈ theory D x → (q.enlarged.tagImage F G_enc).Occurs D x i (inst2 V i w))
    (point : let p := radicalOrder N L (pureCyclotomicRadicand L b)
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
  let p := radicalOrder N L (pureCyclotomicRadicand L b)
  let q := cyclotomicOrder L
  let k_q := r * classDenominator q.enlarged.d q.enlarged.D
  let U := regRep q.E (phi L) (primitiveCol L N)
  let k_p := classDenominator p.d p.enlarged.D
  let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
  let W := normReader p.enlarged q.enlarged ν N k_p
  let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
  let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
  have c := cL.divisor_pureCyclotomic_radicalOrder_cyclicInclusion hL3 hN2 hdvdN hb1 hb hcop
  have proj := cL.divisor_pureCyclotomic_encoded_selectedProjection_modResidue hL3 hN2 hdvdN hb1 hb hcop hr1 hrL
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
    opaque_encodedModResidue_congruence ord_qe pres_q t hr hhom
  exact proj.graph_swap ord_q c.inclusion.target pres_q cong rows point

/-- Unconditional principal `Occurs` witness `(rem one r, zero)` in the encoded tag image. -/
theorem Conductor.divisor_pureCyclotomic_encoded_occurs_principal
    {D : PRAModel} {x : D.V} {L N b r : PTm 1}
    (cL : Conductor D x L)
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

/-- Arithmetic full-ideal `Occurs` witness in the encoded tag image: any full ideal `B` of
`(cyclotomicOrder L).enlarged` with index coprime to `r` realizes
`(rem (weight B q.enlarged.d) r, (orbitQuotient ...).label (classIndex ... B))`. -/
theorem Conductor.divisor_pureCyclotomic_encoded_occurs_of_fullIdeal
    {D : PRAModel} {x : D.V} {L N b r B : PTm 1}
    (cL : Conductor D x L)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (hB : fullIdeal (cyclotomicOrder L).enlarged.E B (cyclotomicOrder L).enlarged.d ∈ theory D x)
    (hcopB : (gcd r (weight B (cyclotomicOrder L).enlarged.d) ≐ one) ∈ theory D x) :
    let p := radicalOrder N L (pureCyclotomicRadicand L b)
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

/-- Coset-representative `Occurs` witness: every consecutive coset index
`i < (orbitQuotient ...).card` is realized together with the residue tag of its decoder class. -/
theorem Conductor.divisor_pureCyclotomic_encoded_occurs_coset_rep
    {D : PRAModel} {x : D.V} {L N b r i : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hi : let p := radicalOrder N L (pureCyclotomicRadicand L b)
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      lt i (orbitQuotient p.enlarged q.enlarged W k_q).card ∈ theory D x) :
    let p := radicalOrder N L (pureCyclotomicRadicand L b)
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
  have c := cL.divisor_pureCyclotomic_radicalOrder_cyclicInclusion hL3 hN2 hdvdN hb1 hb hcop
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

/-- Companion coset-representative `Occurs` witness indexed by `i < N` whenever
`(orbitQuotient ...).card ≐ N`. -/
theorem Conductor.divisor_pureCyclotomic_encoded_occurs_coset_rep_of_card_eq
    {D : PRAModel} {x : D.V} {L N b r i : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hcard : let p := radicalOrder N L (pureCyclotomicRadicand L b)
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      ((orbitQuotient p.enlarged q.enlarged W k_q).card ≐ N) ∈ theory D x)
    (hi : lt i N ∈ theory D x) :
    let p := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let Q := orbitQuotient p.enlarged q.enlarged W k_q
    (q.enlarged.tagImage F Q.encoder).Occurs D x (inst2 F (inst2 Q.decoder i (var 0)) (var 0)) i := by
  have hi' := ipra_fact [hcard, hi] => le_congr (.eqRefl (succ i)) hcard.eqSymm hi
  exact cL.divisor_pureCyclotomic_encoded_occurs_coset_rep hL3 hN2 hdvdN hb1 hb hcop hr1 hi'

/-- Direct Voronoi `graphTests` bridge from encoded orbit-quotient `Occurs` witnesses
over a single conductor `cL : Conductor D x L` and arbitrary divisor `N ∣ L` (`2 ≤ N`). -/
theorem Conductor.divisor_pureCyclotomic_voronoi_graphTests_of_encoded_occurs
    {D : PRAModel} {x : D.V} {L N b r M_v v a w : PTm 1} {V G_v : PTm 2} (F_v : ZB)
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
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
      let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
      ∀ i, lt i N ∈ theory D x → (q.enlarged.tagImage F G_enc).Occurs D x (inst2 V i w) i)
    (points : let p := radicalOrder N L (pureCyclotomicRadicand L b)
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
      ∀ j, lt j M_v ∈ theory D x → (gcd j M_v ≐ one) ∈ theory D x →
        (q.enlarged.tagImage F G_enc).Occurs D x (inst2 G_v j a) (rem (representative N (F_v.val j v)) N)) :
    Voronoi.graphTests V G_v F_v M_v N v a w ∈ theory D x :=
  Voronoi.graphTests_of_cover F_v fun j hj hunit =>
    cL.divisor_pureCyclotomic_encoded_graphCovered_modResidue hL3 hN2 hdvdN hb1 hb hcop hr1 hrL
      rows (points j hj hunit)

/-- Swapped-coordinate Voronoi `graphTests` bridge from encoded orbit-quotient `Occurs` witnesses. -/
theorem Conductor.divisor_pureCyclotomic_voronoi_graphTests_swap_of_encoded_occurs
    {D : PRAModel} {x : D.V} {L N b r M_v v a w : PTm 1} {V G_v : PTm 2} (F_v : ZB)
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b N ≐ one) ∈ theory D x)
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
      let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
      ∀ i, lt i N ∈ theory D x → (q.enlarged.tagImage F G_enc).Occurs D x i (inst2 V i w))
    (points : let p := radicalOrder N L (pureCyclotomicRadicand L b)
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader p.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G_enc := (orbitQuotient p.enlarged q.enlarged W k_q).encoder
      ∀ j, lt j M_v ∈ theory D x → (gcd j M_v ≐ one) ∈ theory D x →
        (q.enlarged.tagImage F G_enc).Occurs D x (rem (representative N (F_v.val j v)) N) (inst2 G_v j a)) :
    Voronoi.graphTests V G_v F_v M_v N v a w ∈ theory D x :=
  Voronoi.graphTests_of_cover F_v fun j hj hunit =>
    cL.divisor_pureCyclotomic_encoded_graphCovered_swap_modResidue hL3 hN2 hdvdN hb1 hb hcop hr1 hrL
      rows (points j hj hunit)

end EncodedOrbitQuotientOccursAndVoronoiBridge

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
