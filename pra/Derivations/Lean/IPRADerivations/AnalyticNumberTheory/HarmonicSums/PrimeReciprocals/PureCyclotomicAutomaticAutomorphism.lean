import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ConductorRadicalSelectedGraphAndPureCyclotomic
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.InvolutiveSeparabilityFilter

/-! # Automatic Galois automorphism index and single-conductor pure-cyclotomic radical orders

Eliminates the external Galois automorphism index `k`, all congruence/coprimality
hypotheses (`hk_cop`, `hk_modL`, `hk_quoN`), AND the ambient conductor `cM` from the
pure-cyclotomic radical-order theorems of `ConductorRadicalSelectedGraphAndPureCyclotomic`:

1. **Section 1 (`AutomaticPureCyclotomicAutomorphismIndex`)**:
   - `pureCyclotomicAutoIndex L N b := one + L * bezoutPosLeft b N`
   - `subst_bezoutPosLeft`, `subst_pureCyclotomicAutoIndex`
   - `pureCyclotomicAutoIndex_rem_L`: `rem k L ≐ rem one L`
   - `pureCyclotomicAutoIndex_quo_L`: `quo k L ≐ bezoutPosLeft b N` (for `2 ≤ L`)
   - `pureCyclotomicAutoIndex_quo_rem_N`: `rem (quo k L * b) N ≐ rem one N`
     (for `2 ≤ L`, `2 ≤ N`, `1 ≤ b`, `gcd b N ≐ one`)
   - `pureCyclotomicAutoIndex_coprime_L`: `gcd k L ≐ one`
   - `coprime_pow_right`: `gcd k L ≐ one → gcd k (pw L e) ≐ one`
   - `pureCyclotomicAutoIndex_coprime_of_dvd_pow`: `gcd k M ≐ one` for any `1 ≤ M ∣ pw L e`
   - `pureCyclotomicAutoIndex_coprime_mul_conductor`: `gcd k (N * L) ≐ one` for `1 ≤ N, L` and `N ∣ L`

2. **Section 2 (`SingleConductorPrimePowerPureCyclotomic`)**:
   For `N := pw p e` (`prime p`, `1 ≤ e`, `N ∣ L`), lifts `cL : Conductor D x L`
   automatically to `cM : Conductor D x (N * L)` via `Conductor.mul_power` and
   `Conductor.congr` (`mul_comm`), yielding `cM`-free, `k`-free, `ω`-free, and
   `hA_*`-free theorems:
   - `Conductor.primePower_pureCyclotomic_radicalOrder_orderData`
   - `Conductor.primePower_pureCyclotomic_radicalOrder_cyclicInclusion`
   - `Conductor.primePower_pureCyclotomic_radicalOrder_eulerProjection_modResidue`
   - `Conductor.primePower_pureCyclotomic_radicalOrder_selectedProjection_modResidue`
   - `Conductor.primePower_pureCyclotomic_radicalOrder_tagImage_card_le_modResidue`
   - `Conductor.primePower_pureCyclotomic_radicalOrder_graphCovered_modResidue`
   - `Conductor.primePower_pureCyclotomic_radicalOrder_graphCovered_swap_modResidue`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (determinant_congr_matEq matEq matMul subst_condVal subst_isEq)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (regRep)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (bezoutPosLeft bezoutPosRight bezout_pos_eq blockPowerAction modResidueTag)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Automatic pure-cyclotomic Galois automorphism index
-- ============================================================================

section AutomaticPureCyclotomicAutomorphismIndex

theorem subst_bezoutPosLeft {n m : ℕ} (σ : Fin n → PTm m) (q₁ q₂ : PTm n) :
    Syn.subst σ (bezoutPosLeft q₁ q₂) = bezoutPosLeft (Syn.subst σ q₁) (Syn.subst σ q₂) := by
  simp only [bezoutPosLeft, subst_condVal, subst_isEq, PTm.subst_add, PTm.subst_mul,
    PTm.subst_monus, Bezout.subst_cur, PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

/-- Closed-form automorphism index `k := 1 + L * bezoutPosLeft b N` satisfying
`k ≡ 1 (mod L)`, `((k - 1) / L) * b ≡ 1 (mod N)`, and `gcd k (L^e) = 1`. -/
def pureCyclotomicAutoIndex {n : ℕ} (L N b : PTm n) : PTm n :=
  one + L * bezoutPosLeft b N

ipra_subst pureCyclotomicAutoIndex [PTm.subst_add, PTm.subst_mul,
  InductTactics.subst_one, subst_bezoutPosLeft]

/-- `rem (pureCyclotomicAutoIndex L N b) L ≐ rem one L`. -/
theorem pureCyclotomicAutoIndex_rem_L {n : ℕ} {Γ : List (Fm PTm n)} (L N b : PTm n) :
    Γ ⊢[PRAAx] rem (pureCyclotomicAutoIndex L N b) L ≐ rem one L :=
  Division.rem_add_mul one L (bezoutPosLeft b N)

/-- `quo (pureCyclotomicAutoIndex L N b) L ≐ bezoutPosLeft b N` for `2 ≤ L`. -/
theorem pureCyclotomicAutoIndex_quo_L {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm n}
    (N b : PTm n) (hL2 : Γ ⊢[PRAAx] le two L) :
    Γ ⊢[PRAAx] quo (pureCyclotomicAutoIndex L N b) L ≐ bezoutPosLeft b N := by
  have hpos : Γ ⊢[PRAAx] L ≐ succ (pred L) :=
    Common.pos_of_one_le (le_trans Common.one_le_two hL2)
  have heq : Γ ⊢[PRAAx] pureCyclotomicAutoIndex L N b ≐ L * bezoutPosLeft b N + one :=
    add_comm one (L * bezoutPosLeft b N)
  exact (div_mod_unique_at hpos heq hL2).andE₁

/-- `rem (quo (pureCyclotomicAutoIndex L N b) L * b) N ≐ rem one N` whenever
`2 ≤ L`, `2 ≤ N`, `1 ≤ b`, and `gcd b N ≐ one`. -/
theorem pureCyclotomicAutoIndex_quo_rem_N {n : ℕ} {Γ : List (Fm PTm n)} {L N b : PTm n}
    (hL2 : Γ ⊢[PRAAx] le two L)
    (hN2 : Γ ⊢[PRAAx] le two N)
    (hb1 : Γ ⊢[PRAAx] le one b)
    (hcop : Γ ⊢[PRAAx] gcd b N ≐ one) :
    Γ ⊢[PRAAx] rem (quo (pureCyclotomicAutoIndex L N b) L * b) N ≐ rem one N := by
  have hq := pureCyclotomicAutoIndex_quo_L N b hL2
  have hN1 : Γ ⊢[PRAAx] le one N := le_trans Common.one_le_two hN2
  have hbez : Γ ⊢[PRAAx] bezoutPosLeft b N * b ≐ one + N * bezoutPosRight b N :=
    (bezout_pos_eq hcop hb1 hN1).eqTrans
      ((add_comm (bezoutPosRight b N * N) one).eqTrans
        (congrAdd (.eqRefl one) (mul_comm (bezoutPosRight b N) N)))
  have h1 := congrAp2 remF (congrMul hq (.eqRefl b)) (.eqRefl N)
  exact h1.eqTrans ((congrAp2 remF hbez (.eqRefl N)).eqTrans
    (Division.rem_add_mul one N (bezoutPosRight b N)))

/-- `gcd (pureCyclotomicAutoIndex L N b) L ≐ one`. -/
theorem pureCyclotomicAutoIndex_coprime_L {n : ℕ} {Γ : List (Fm PTm n)} (L N b : PTm n) :
    Γ ⊢[PRAAx] gcd (pureCyclotomicAutoIndex L N b) L ≐ one :=
  Gcd.coprime_of_one_add_mul (.eqRefl (pureCyclotomicAutoIndex L N b))

/-- Coprimality propagates to powers on the right: `gcd k L ≐ 1 → gcd k (L^e) ≐ 1`. -/
theorem coprime_pow_right {n : ℕ} {Γ : List (Fm PTm n)} {k L : PTm n} (e : PTm n)
    (h : Γ ⊢[PRAAx] gcd k L ≐ one) :
    Γ ⊢[PRAAx] gcd k (pw L e) ≐ one := by
  ipra_binduct e using [Gcd.subst_gcd, pw, subst_ap2, InductTactics.subst_one]
  · exact (Gcd.congrGcd (.eqRefl k) (pw_zero L)).eqTrans
      (DiophantineNumberTheory.Coprime.coprime_one k)
  · ipra_step [ih] using [Gcd.subst_gcd, pw, subst_ap2, InductTactics.subst_one]
    ipra_scope j sh Δ
    have hsh : Δ ⊢[PRAAx] gcd (sh k) (sh L) ≐ one := (Gcd.shift_coprime h).wk
    have hc : Δ ⊢[PRAAx] gcd (sh k) (sh L * pw (sh L) j) ≐ one :=
      Gcd.coprime_symm ((Gcd.gcd_mul_of_coprime (pw (sh L) j) (Gcd.coprime_symm hsh)).eqTrans
        (Gcd.coprime_symm ih))
    exact (Gcd.congrGcd (.eqRefl (sh k)) (pw_succ (sh L) j)).eqTrans
      ((Gcd.congrGcd (.eqRefl (sh k)) (mul_comm (pw (sh L) j) (sh L))).eqTrans hc)

/-- `gcd (pureCyclotomicAutoIndex L N b) M ≐ one` for any `1 ≤ M` dividing `pw L e`. -/
theorem pureCyclotomicAutoIndex_coprime_of_dvd_pow {n : ℕ} {Γ : List (Fm PTm n)}
    {L N b M e : PTm n}
    (hM1 : Γ ⊢[PRAAx] le one M)
    (hdvd : Γ ⊢[PRAAx] dvd M (pw L e)) :
    Γ ⊢[PRAAx] gcd (pureCyclotomicAutoIndex L N b) M ≐ one := by
  let k := pureCyclotomicAutoIndex L N b
  have hk_pow : Γ ⊢[PRAAx] gcd k (pw L e) ≐ one :=
    coprime_pow_right e (pureCyclotomicAutoIndex_coprime_L L N b)
  refine .orE (zero_or_succ (gcd k M)) ?_ ?_
  · let Δ := (gcd k M ≐ zero) :: Γ
    exact .botE _ (succ_ne_zero ((Common.pos_of_one_le hM1.wk).eqSymm.eqTrans
      (Gcd.eq_zero_right (a := k) (b := M) Prf.hyp0)))
  · let Δ := (gcd k M ≐ succ (pred (gcd k M))) :: Γ
    have hd := gcd_dvd_at (Γ := Δ) (a := k) (b := M) Prf.hyp0
    have hdp : Δ ⊢[PRAAx] dvd (gcd k M) (pw L e) := dvd_trans_all hd.andE₂ hdvd.wk
    have hd1 : Δ ⊢[PRAAx] dvd (gcd k M) one :=
      dvd_congr hk_pow.wk (gcd_greatest_of_dvd hd.andE₁ hdp)
    exact le_antisymm (dvd_le_of_pos hd1 (Common.pos_of_one_le (le_refl one)))
      (le_congr (.eqRefl one) Prf.hyp0.eqSymm (by ipra_le!))

/-- `gcd (pureCyclotomicAutoIndex L N b) (N * L) ≐ one` whenever `1 ≤ L`, `1 ≤ N`, and `N ∣ L`. -/
theorem pureCyclotomicAutoIndex_coprime_mul_conductor {n : ℕ} {Γ : List (Fm PTm n)}
    {L N b : PTm n}
    (hL1 : Γ ⊢[PRAAx] le one L)
    (hN1 : Γ ⊢[PRAAx] le one N)
    (hdvdN : Γ ⊢[PRAAx] dvd N L) :
    Γ ⊢[PRAAx] gcd (pureCyclotomicAutoIndex L N b) (N * L) ≐ one := by
  have hM1 : Γ ⊢[PRAAx] le one (N * L) := Common.one_le_mul N L hN1 hL1
  have hfac := factor_of_dvd hdvdN
  have hdvd_sq : Γ ⊢[PRAAx] dvd (N * L) (pw L two) := by
    have h1 : Γ ⊢[PRAAx] dvd (N * L) (L * L) :=
      dvd_of_multiple (k := quo L N)
        ((congrMul hfac (.eqRefl L)).eqTrans (by ipra_ring))
    exact dvd_congr (Common.pw_two L).eqSymm h1
  exact pureCyclotomicAutoIndex_coprime_of_dvd_pow hM1 hdvd_sq

end AutomaticPureCyclotomicAutomorphismIndex

-- ============================================================================
-- Section 2: Single-conductor prime-power pure-cyclotomic radical orders
-- ============================================================================

section SingleConductorPrimePowerPureCyclotomic

private theorem primePower_setup {D : PRAModel} {x : D.V} {L p e b : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hdvdN : dvd (pw p e) L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hcop : (gcd b (pw p e) ≐ one) ∈ theory D x) :
    let N := pw p e
    let M := N * L
    let k := pureCyclotomicAutoIndex L N b
    Conductor D x M ∧
    le (succ two) M ∈ theory D x ∧
    le two N ∈ theory D x ∧
    dvd (N * L) M ∈ theory D x ∧
    (gcd k M ≐ one) ∈ theory D x ∧
    (rem k L ≐ rem one L) ∈ theory D x ∧
    (rem (quo k L * b) N ≐ rem one N) ∈ theory D x := by
  intro N M k
  have cM : Conductor D x M :=
    (cL.mul_power e hp).congr (of_derivation .nil (mul_comm L N))
  have hN2 : le two N ∈ theory D x := by
    ipra_derive [hp, he]
    have he_eq : _ ⊢[PRAAx] e ≐ succ (pred e) := Common.pos_of_one_le he
    have hp_ge2 : _ ⊢[PRAAx] le two p := hp.andE₁
    have hpow : _ ⊢[PRAAx] pw p e ≐ p * pw p (pred e) :=
      (congrAp2 powF he_eq (.eqRefl p)).eqTrans
        ((pw_succ p (pred e)).eqTrans (mul_comm (pw p (pred e)) p))
    have hp1 : _ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp_ge2
    exact le_congr (Common.mul_one_right two) hpow.eqSymm
      (Common.mul_le_mul hp_ge2 (pw_one_le hp1 (pred e)))
  have hN1 : le one N ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hL1 : le one L ∈ theory D x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hL2 : le two L ∈ theory D x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le two (succ two)) hL3
  have hM3 : le (succ two) M ∈ theory D x :=
    ipra_fact [hN1, hL3] => le_congr (one_mul (succ two)) (.eqRefl M) (Common.mul_le_mul hN1 hL3)
  have hdvdNL : dvd (N * L) M ∈ theory D x := of_derivation .nil (dvd_refl M)
  have hk_cop : (gcd k M ≐ one) ∈ theory D x :=
    ipra_fact [hL1, hN1, hdvdN] => pureCyclotomicAutoIndex_coprime_mul_conductor hL1 hN1 hdvdN
  have hk_modL : (rem k L ≐ rem one L) ∈ theory D x :=
    of_derivation .nil (pureCyclotomicAutoIndex_rem_L L N b)
  have hk_quoN : (rem (quo k L * b) N ≐ rem one N) ∈ theory D x :=
    ipra_fact [hL2, hN2, hb1, hcop] => pureCyclotomicAutoIndex_quo_rem_N hL2 hN2 hb1 hcop
  exact ⟨cM, hM3, hN2, hdvdNL, hk_cop, hk_modL, hk_quoN⟩

/-- Single-conductor `orderData` for `radicalOrder (pw p e) L (pureCyclotomicRadicand L b)`. -/
theorem Conductor.primePower_pureCyclotomic_radicalOrder_orderData
    {D : PRAModel} {x : D.V} {L p e b : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hdvdN : dvd (pw p e) L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b (pw p e) ≐ one) ∈ theory D x) :
    let N := pw p e
    let A := pureCyclotomicRadicand L b
    orderData (radicalOrder N L A).E (radicalOrder N L A).e (N * phi L)
      (radicalOrder N L A).D ∈ theory D x := by
  obtain ⟨cM, hM3, hN2, hdvdNL, hk_cop, hk_modL, hk_quoN⟩ :=
    primePower_setup cL hL3 hp he hdvdN hb1 hcop
  exact cL.pureCyclotomic_radicalOrder_orderData cM hL3 hM3 hN2 hdvdN hdvdNL hb
    hk_cop hk_modL hk_quoN

/-- Single-conductor `CyclicInclusion` for `radicalOrder (pw p e) L (pureCyclotomicRadicand L b)`
over `cyclotomicOrder L`. -/
theorem Conductor.primePower_pureCyclotomic_radicalOrder_cyclicInclusion
    {D : PRAModel} {x : D.V} {L p e b : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hdvdN : dvd (pw p e) L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b (pw p e) ≐ one) ∈ theory D x) :
    let N := pw p e
    let ord := radicalOrder N L (pureCyclotomicRadicand L b)
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    CyclicInclusion D x ord q (blockPowerAction U N (phi L)) (projection N (phi L))
      (inclusion N (phi L)) N := by
  obtain ⟨cM, hM3, hN2, hdvdNL, hk_cop, hk_modL, hk_quoN⟩ :=
    primePower_setup cL hL3 hp he hdvdN hb1 hcop
  exact cL.pureCyclotomic_radicalOrder_cyclicInclusion cM hL3 hM3 hN2 hdvdN hdvdNL hb
    hk_cop hk_modL hk_quoN

/-- Single-conductor `EulerProjection` at `F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`)
and `B₀ := L` for `radicalOrder (pw p e) L (pureCyclotomicRadicand L b)`. -/
theorem Conductor.primePower_pureCyclotomic_radicalOrder_eulerProjection_modResidue
    {D : PRAModel} {x : D.V} {L p e b r : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hdvdN : dvd (pw p e) L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b (pw p e) ≐ one) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x) :
    let N := pw p e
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
  obtain ⟨cM, hM3, hN2, hdvdNL, hk_cop, hk_modL, hk_quoN⟩ :=
    primePower_setup cL hL3 hp he hdvdN hb1 hcop
  have hN1 : le one (pw p e) ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hdvdL : dvd L (pw p e * L) ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (mul_comm (pw p e) L))
  exact cL.radicalOrder_eulerProjection_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)
    hr1 hrL

/-- Single-conductor `SelectedProjection` at `F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`)
and `B₀ := L` for `radicalOrder (pw p e) L (pureCyclotomicRadicand L b)`. -/
theorem Conductor.primePower_pureCyclotomic_radicalOrder_selectedProjection_modResidue
    {D : PRAModel} {x : D.V} {L p e b r : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hdvdN : dvd (pw p e) L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b (pw p e) ≐ one) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x) :
    let N := pw p e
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
  obtain ⟨cM, hM3, hN2, hdvdNL, hk_cop, hk_modL, hk_quoN⟩ :=
    primePower_setup cL hL3 hp he hdvdN hb1 hcop
  exact cL.pureCyclotomic_radicalOrder_selectedProjection_modResidue cM hL3 hM3 hN2 hdvdN hdvdNL hb
    hk_cop hk_modL hk_quoN hr1 hrL

/-- Single-conductor tag-image cardinality upper bound `card ≤ pw p e` at
`F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`). -/
theorem Conductor.primePower_pureCyclotomic_radicalOrder_tagImage_card_le_modResidue
    {D : PRAModel} {x : D.V} {L p e b r : PTm 1}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hdvdN : dvd (pw p e) L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b (pw p e) ≐ one) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x) :
    let N := pw p e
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
  obtain ⟨cM, hM3, hN2, hdvdNL, hk_cop, hk_modL, hk_quoN⟩ :=
    primePower_setup cL hL3 hp he hdvdN hb1 hcop
  have hN1 : le one (pw p e) ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hdvdL : dvd L (pw p e * L) ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (mul_comm (pw p e) L))
  exact cL.radicalOrder_tagImage_card_le_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)
    hr1 hrL

/-- Single-conductor `BoundedClasses.graphCovered` for
`radicalOrder (pw p e) L (pureCyclotomicRadicand L b)`. -/
theorem Conductor.primePower_pureCyclotomic_radicalOrder_graphCovered_modResidue
    {D : PRAModel} {x : D.V} {L p e b r w y y_r : PTm 1} {V : PTm 2}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hdvdN : dvd (pw p e) L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b (pw p e) ≐ one) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (rows : let N := pw p e
      let ord := radicalOrder N L (pureCyclotomicRadicand L b)
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator ord.d ord.enlarged.D
      let ν := cyclicReader ord q (transportMatrix ord ord (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader ord.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G := orbitReader ord.enlarged q.enlarged W k_q
      ∀ i, lt i N ∈ theory D x → (q.enlarged.tagImage F G).Occurs D x (inst2 V i w) i)
    (point : let N := pw p e
      let ord := radicalOrder N L (pureCyclotomicRadicand L b)
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator ord.d ord.enlarged.D
      let ν := cyclicReader ord q (transportMatrix ord ord (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader ord.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G := orbitReader ord.enlarged q.enlarged W k_q
      (q.enlarged.tagImage F G).Occurs D x y y_r) :
    BoundedClasses.graphCovered D x V (pw p e) w y y_r := by
  obtain ⟨cM, hM3, hN2, hdvdNL, hk_cop, hk_modL, hk_quoN⟩ :=
    primePower_setup cL hL3 hp he hdvdN hb1 hcop
  exact cL.pureCyclotomic_radicalOrder_graphCovered_modResidue cM hL3 hM3 hN2 hdvdN hdvdNL hb
    hk_cop hk_modL hk_quoN hr1 hrL rows point

/-- Swapped-coordinate variant of
`Conductor.primePower_pureCyclotomic_radicalOrder_graphCovered_modResidue`. -/
theorem Conductor.primePower_pureCyclotomic_radicalOrder_graphCovered_swap_modResidue
    {D : PRAModel} {x : D.V} {L p e b r w y y_r : PTm 1} {V : PTm 2}
    (cL : Conductor D x L)
    (hL3 : le (succ two) L ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hdvdN : dvd (pw p e) L ∈ theory D x)
    (hb1 : le one b ∈ theory D x)
    (hb : lt b (phi L) ∈ theory D x)
    (hcop : (gcd b (pw p e) ≐ one) ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (rows : let N := pw p e
      let ord := radicalOrder N L (pureCyclotomicRadicand L b)
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator ord.d ord.enlarged.D
      let ν := cyclicReader ord q (transportMatrix ord ord (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader ord.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G := orbitReader ord.enlarged q.enlarged W k_q
      ∀ i, lt i N ∈ theory D x → (q.enlarged.tagImage F G).Occurs D x i (inst2 V i w))
    (point : let N := pw p e
      let ord := radicalOrder N L (pureCyclotomicRadicand L b)
      let q := cyclotomicOrder L
      let k_q := r * classDenominator q.enlarged.d q.enlarged.D
      let U := regRep q.E (phi L) (primitiveCol L N)
      let k_p := classDenominator ord.d ord.enlarged.D
      let ν := cyclicReader ord q (transportMatrix ord ord (blockPowerAction U N (phi L))) (projection N (phi L)) N
      let W := normReader ord.enlarged q.enlarged ν N k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
      let G := orbitReader ord.enlarged q.enlarged W k_q
      (q.enlarged.tagImage F G).Occurs D x y_r y) :
    BoundedClasses.graphCovered D x V (pw p e) w y y_r := by
  obtain ⟨cM, hM3, hN2, hdvdNL, hk_cop, hk_modL, hk_quoN⟩ :=
    primePower_setup cL hL3 hp he hdvdN hb1 hcop
  have hN1 : le one (pw p e) ∈ theory D x := ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hdvdL : dvd L (pw p e * L) ∈ theory D x :=
    of_derivation .nil (dvd_of_multiple (mul_comm (pw p e) L))
  exact cL.radicalOrder_graphCovered_swap_modResidue_of_conductor cM hL3 hM3 hdvdN hdvdL hN1
    (ipra_fact [hb] => pureCyclotomicRadicand_integerRows hb)
    (cL.pureCyclotomicRadicand_op_det_nonzero hL3 hb)
    hk_cop hk_modL
    (cM.pureCyclotomicWitness_root hL3 hM3 hN1 hdvdNL hb)
    (cM.pureCyclotomicWitness_twist hL3 hM3 hN2 hdvdN hdvdNL hk_cop hk_modL hk_quoN)
    hr1 hrL rows point

end SingleConductorPrimePowerPureCyclotomic

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
