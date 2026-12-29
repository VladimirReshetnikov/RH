import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ConstructiveChineseRemainder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiTwistAgreementDivisibility
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicCharacterTwistDivisibility

/-! # Constructive CRT characters and agreement-driven Voronoi divisibility

Combines:
- `ConstructiveChineseRemainder` (`crtSolve`, `crtLcm`, `crtSolve_of_coprime`, `crtSolve_unique`)
- `VoronoiTwistAgreementDivisibility` (`term_mul_at_one_of_twistAgreement`,
  `term_mul_y_one_of_twistAgreement`, `dvd_term_of_twistAgreement_not_dvd`,
  `dvd_charge_of_twistAgreement_not_dvd`, `dvd_term_of_odd_power_congr`,
  `dvd_charge_of_odd_power_congr`)
- `CyclicCharacterTwistDivisibility` (`CyclicNormCharacter`, `OnClasses`,
  `SplitFamily.primePowerCharTag_cyclicNormCharacter`)

to provide:
1. Constructive CRT combination of coprime cyclic characters:
   - `crtCharTag`, `crtCharTag_at`, `crtCharTag_eq_zero`, `crtCharTag_lt`, `crtCharTag_add`
   - `CyclicNormCharacter.crtCombine` (exact output modulus `R₁ * R₂`)
   - `CyclicNormCharacter.crtCombine_card_le` (`card ≤ R₁ * R₂`)
2. `twistAgreement`-driven `term` and `charge` divisibility eliminating both `compat` and `atNeg`:
   - `OnClasses.dvd_term_mul_at_one_of_twistAgreement`
   - `OnClasses.dvd_term_mul_y_one_of_twistAgreement`
   - `CyclicNormCharacter.dvd_term_of_twistAgreement_not_dvd`
   - `CyclicNormCharacter.dvd_charge_of_twistAgreement_not_dvd`
   - `CyclicNormCharacter.dvd_term_of_odd_power_congr`
   - `CyclicNormCharacter.dvd_charge_of_odd_power_congr`
3. Auxiliary-prime-free `SplitFamily` specializations from `twistAgreement`:
   - `SplitFamily.oddPrimePower_dvd_term_of_twistAgreement`
   - `SplitFamily.oddPrimePower_dvd_charge_of_twistAgreement`
   - `SplitFamily.dyadicPower_dvd_term_of_twistAgreement`
   - `SplitFamily.dyadicPower_dvd_charge_of_twistAgreement`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (crtLcm crtLcm_of_coprime crtSolve subst_crtSolve crtSolve_of_coprime crtSolve_unique
   primePowerCharTag primePowerModulus primePowerModulus_eq_pow_odd
   primePowerModulus_one_le)
open LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix (term charge)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
  (SplitFamily twistAgreement
   term_mul_at_one_of_twistAgreement term_mul_y_one_of_twistAgreement
   dvd_term_of_twistAgreement_not_dvd dvd_charge_of_twistAgreement_not_dvd
   dvd_term_of_odd_power_congr dvd_charge_of_odd_power_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors (multiplier)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs)

-- ============================================================================
-- Section 1: Constructive CRT combination of coprime cyclic characters
-- ============================================================================

section PureCRT

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem rem_one_eq_zero' (t : PTm n) : Γ ⊢[PRAAx] rem t one ≐ zero :=
  le_antisymm
    (Common.le_of_lt_succ (div_mod_at (x := t) (Common.succ_pos zero)).andE₂)
    (zero_le _)

private theorem rem_eq_of_coprime' {A B r s : PTm n} (hcop : Γ ⊢[PRAAx] gcd A B ≐ one) :
    Γ ⊢[PRAAx] rem r (gcd A B) ≐ rem s (gcd A B) :=
  (congrAp2 remF (.eqRefl r) hcop).eqTrans
    ((rem_one_eq_zero' r).eqTrans
      ((rem_one_eq_zero' s).eqSymm.eqTrans (congrAp2 remF (.eqRefl s) hcop.eqSymm)))

theorem crtCharTag_eq_zero {F₁ F₂ : PTm 2} {R₁ R₂ u y : PTm n}
    (hR₁ : Γ ⊢[PRAAx] le one R₁) (hR₂ : Γ ⊢[PRAAx] le one R₂)
    (hcop : Γ ⊢[PRAAx] gcd R₁ R₂ ≐ one)
    (hz₁ : Γ ⊢[PRAAx] inst2 F₁ u y ≐ zero) (hz₂ : Γ ⊢[PRAAx] inst2 F₂ u y ≐ zero) :
    Γ ⊢[PRAAx] crtSolve R₁ R₂ (inst2 F₁ u y) (inst2 F₂ u y) ≐ zero := by
  have hlt0 : Γ ⊢[PRAAx] lt zero (crtLcm R₁ R₂) :=
    lt_congr (.eqRefl zero) (crtLcm_of_coprime hcop).eqSymm
      (Common.one_le_mul R₁ R₂ hR₁ hR₂)
  have hr₁ : Γ ⊢[PRAAx] rem zero R₁ ≐ rem (inst2 F₁ u y) R₁ :=
    (rem_zero R₁).eqTrans ((rem_zero R₁).eqSymm.eqTrans (rem_of_eq hz₁.eqSymm))
  have hr₂ : Γ ⊢[PRAAx] rem zero R₂ ≐ rem (inst2 F₂ u y) R₂ :=
    (rem_zero R₂).eqTrans ((rem_zero R₂).eqSymm.eqTrans (rem_of_eq hz₂.eqSymm))
  exact (crtSolve_unique hR₁ hR₂ (rem_eq_of_coprime' hcop) hlt0 hr₁ hr₂).eqSymm

theorem crtCharTag_lt {F₁ F₂ : PTm 2} {R₁ R₂ u y : PTm n}
    (hR₁ : Γ ⊢[PRAAx] le one R₁) (hR₂ : Γ ⊢[PRAAx] le one R₂)
    (hcop : Γ ⊢[PRAAx] gcd R₁ R₂ ≐ one) :
    Γ ⊢[PRAAx] lt (crtSolve R₁ R₂ (inst2 F₁ u y) (inst2 F₂ u y)) (R₁ * R₂) :=
  (crtSolve_of_coprime hR₁ hR₂ hcop).andE₁

theorem crtCharTag_add {F₁ F₂ : PTm 2} {R₁ R₂ u v y : PTm n}
    (hR₁ : Γ ⊢[PRAAx] le one R₁) (hR₂ : Γ ⊢[PRAAx] le one R₂)
    (hcop : Γ ⊢[PRAAx] gcd R₁ R₂ ≐ one)
    (hadd₁ : Γ ⊢[PRAAx] inst2 F₁ (u * v) y ≐ rem (inst2 F₁ u y + inst2 F₁ v y) R₁)
    (hadd₂ : Γ ⊢[PRAAx] inst2 F₂ (u * v) y ≐ rem (inst2 F₂ u y + inst2 F₂ v y) R₂) :
    Γ ⊢[PRAAx] crtSolve R₁ R₂ (inst2 F₁ (u * v) y) (inst2 F₂ (u * v) y) ≐
      rem (crtSolve R₁ R₂ (inst2 F₁ u y) (inst2 F₂ u y) +
           crtSolve R₁ R₂ (inst2 F₁ v y) (inst2 F₂ v y)) (R₁ * R₂) := by
  let cu := crtSolve R₁ R₂ (inst2 F₁ u y) (inst2 F₂ u y)
  let cv := crtSolve R₁ R₂ (inst2 F₁ v y) (inst2 F₂ v y)
  let w := rem (cu + cv) (R₁ * R₂)
  have hsu := crtSolve_of_coprime (r := inst2 F₁ u y) (s := inst2 F₂ u y) hR₁ hR₂ hcop
  have hsv := crtSolve_of_coprime (r := inst2 F₁ v y) (s := inst2 F₂ v y) hR₁ hR₂ hcop
  have hpos := Common.pos_of_one_le (Common.one_le_mul R₁ R₂ hR₁ hR₂)
  have hwlt : Γ ⊢[PRAAx] lt w (crtLcm R₁ R₂) :=
    lt_congr (.eqRefl w) (crtLcm_of_coprime hcop).eqSymm (div_mod_at (x := cu + cv) hpos).andE₂
  have hw₁ : Γ ⊢[PRAAx] rem w R₁ ≐ rem (inst2 F₁ (u * v) y) R₁ := by
    have e1 := rem_rem_of_dvd (Γ := Γ) (x := cu + cv) (dvd_of_multiple (.eqRefl (R₁ * R₂)))
    have e2 := Division.rem_add_congr_all
      ((rem_rem_of_dvd (Γ := Γ) (x := cu) (dvd_refl R₁)).eqSymm.eqTrans
        ((rem_of_eq hsu.andE₂.andE₁).eqTrans (rem_rem_of_dvd (Γ := Γ) (dvd_refl R₁))))
      ((rem_rem_of_dvd (Γ := Γ) (x := cv) (dvd_refl R₁)).eqSymm.eqTrans
        ((rem_of_eq hsv.andE₂.andE₁).eqTrans (rem_rem_of_dvd (Γ := Γ) (dvd_refl R₁))))
    have e3 := (rem_of_eq hadd₁).eqTrans (rem_rem_of_dvd (Γ := Γ) (dvd_refl R₁))
    exact e1.eqTrans (e2.eqTrans e3.eqSymm)
  have hw₂ : Γ ⊢[PRAAx] rem w R₂ ≐ rem (inst2 F₂ (u * v) y) R₂ := by
    have e1 := rem_rem_of_dvd (Γ := Γ) (x := cu + cv) (dvd_of_multiple (mul_comm R₁ R₂))
    have e2 := Division.rem_add_congr_all
      ((rem_rem_of_dvd (Γ := Γ) (x := cu) (dvd_refl R₂)).eqSymm.eqTrans
        ((rem_of_eq hsu.andE₂.andE₂).eqTrans (rem_rem_of_dvd (Γ := Γ) (dvd_refl R₂))))
      ((rem_rem_of_dvd (Γ := Γ) (x := cv) (dvd_refl R₂)).eqSymm.eqTrans
        ((rem_of_eq hsv.andE₂.andE₂).eqTrans (rem_rem_of_dvd (Γ := Γ) (dvd_refl R₂))))
    have e3 := (rem_of_eq hadd₂).eqTrans (rem_rem_of_dvd (Γ := Γ) (dvd_refl R₂))
    exact e1.eqTrans (e2.eqTrans e3.eqSymm)
  exact (crtSolve_unique hR₁ hR₂ (rem_eq_of_coprime' hcop) hwlt hw₁ hw₂).eqSymm

end PureCRT

/-- Constructive CRT combination of two binary additive character tags modulo `R₁` and `R₂`. -/
def crtCharTag (F₁ F₂ : PTm 2) (R₁ R₂ : PTm 1) : PTm 2 :=
  crtSolve (inst1 R₁ (var 1)) (inst1 R₂ (var 1))
    (inst2 F₁ (var 0) (var 1)) (inst2 F₂ (var 0) (var 1))

theorem crtCharTag_at (F₁ F₂ : PTm 2) (R₁ R₂ u : PTm 1) :
    inst2 (crtCharTag F₁ F₂ R₁ R₂) u (var 0) =
      crtSolve R₁ R₂ (inst2 F₁ u (var 0)) (inst2 F₂ u (var 0)) := by
  change Syn.subst ![u, var 0] (crtCharTag F₁ F₂ R₁ R₂) = _
  simp only [crtCharTag, subst_crtSolve, subst_inst2, subst_inst1,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]

variable {D : PRAModel} {x : D.V} {E d r r₁ r₂ R₁ R₂ l M N e t_hor p k j : PTm 1}
  {F F₁ F₂ χ : PTm 2} {b : ClassImage} {A : TraceOrder 1} {G : RowGenerator 1}

/-- Combine two `CyclicNormCharacter`s with coprime output moduli `R₁, R₂` into a
`CyclicNormCharacter` of order `R₁ * R₂` defined on units coprime to `r₁ * r₂`. -/
theorem CyclicNormCharacter.crtCombine
    (hom₁ : CyclicNormCharacter D x E d r₁ R₁ F₁)
    (hom₂ : CyclicNormCharacter D x E d r₂ R₂ F₂)
    (hcop : (gcd R₁ R₂ ≐ one) ∈ theory D x) :
    CyclicNormCharacter D x E d (r₁ * r₂) (R₁ * R₂) (crtCharTag F₁ F₂ R₁ R₂) where
  posR := ipra_fact [h1 := hom₁.posR, h2 := hom₂.posR] => Common.one_le_mul R₁ R₂ h1 h2
  oneF := by
    rw [crtCharTag_at]
    exact ipra_fact [hR₁ := hom₁.posR, hR₂ := hom₂.posR, hcop,
      hz₁ := hom₁.oneF, hz₂ := hom₂.oneF] =>
      crtCharTag_eq_zero hR₁ hR₂ hcop hz₁ hz₂
  reducedF := fun _ => by
    rw [crtCharTag_at]
    exact ipra_fact [hR₁ := hom₁.posR, hR₂ := hom₂.posR, hcop] =>
      crtCharTag_lt hR₁ hR₂ hcop
  addF := fun hu hv => by
    have hu1 : (gcd r₁ _ ≐ one) ∈ theory D x :=
      ipra_fact [hu] => Gcd.coprime_divisors hu (dvd_of_multiple (.eqRefl (r₁ * r₂))) (dvd_refl _)
    have hu2 : (gcd r₂ _ ≐ one) ∈ theory D x :=
      ipra_fact [hu] => Gcd.coprime_divisors hu (dvd_of_multiple (mul_comm r₁ r₂)) (dvd_refl _)
    have hv1 : (gcd r₁ _ ≐ one) ∈ theory D x :=
      ipra_fact [hv] => Gcd.coprime_divisors hv (dvd_of_multiple (.eqRefl (r₁ * r₂))) (dvd_refl _)
    have hv2 : (gcd r₂ _ ≐ one) ∈ theory D x :=
      ipra_fact [hv] => Gcd.coprime_divisors hv (dvd_of_multiple (mul_comm r₁ r₂)) (dvd_refl _)
    rw [crtCharTag_at, crtCharTag_at, crtCharTag_at]
    exact ipra_fact [hR₁ := hom₁.posR, hR₂ := hom₂.posR, hcop,
      hadd₁ := hom₁.addF hu1 hv1, hadd₂ := hom₂.addF hu2 hv2] =>
      crtCharTag_add hR₁ hR₂ hcop hadd₁ hadd₂
  principalF := fun hu hn => by
    have hu1 : (gcd r₁ _ ≐ one) ∈ theory D x :=
      ipra_fact [hu] => Gcd.coprime_divisors hu (dvd_of_multiple (.eqRefl (r₁ * r₂))) (dvd_refl _)
    have hu2 : (gcd r₂ _ ≐ one) ∈ theory D x :=
      ipra_fact [hu] => Gcd.coprime_divisors hu (dvd_of_multiple (mul_comm r₁ r₂)) (dvd_refl _)
    rw [crtCharTag_at]
    exact ipra_fact [hR₁ := hom₁.posR, hR₂ := hom₂.posR, hcop,
      hz₁ := hom₁.principalF hu1 hn, hz₂ := hom₂.principalF hu2 hn] =>
      crtCharTag_eq_zero hR₁ hR₂ hcop hz₁ hz₂

/-- Cardinality bound `card ≤ R₁ * R₂` for the CRT-combined cyclic character quotient. -/
theorem CyclicNormCharacter.crtCombine_card_le
    (P : OrderProgram)
    (ordP : orderData P.E P.e P.d P.D ∈ theory D x)
    (hr₁ : le one r₁ ∈ theory D x) (hr₂ : le one r₂ ∈ theory D x)
    (hom₁ : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r₁ R₁ F₁)
    (hom₂ : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r₂ R₂ F₂)
    (hcop : (gcd R₁ R₂ ≐ one) ∈ theory D x) :
    let r := r₁ * r₂
    le (characterValues P (canonicalCharacterModulus P r) (crtCharTag F₁ F₂ R₁ R₂)).card
      (R₁ * R₂) ∈ theory D x := by
  have hr : le one (r₁ * r₂) ∈ theory D x :=
    ipra_fact [hr₁, hr₂] => Common.one_le_mul r₁ r₂ hr₁ hr₂
  exact (hom₁.crtCombine hom₂ hcop).card_le_canonical ordP hr

-- ============================================================================
-- Section 2: `twistAgreement`-driven `term` / `charge` divisibility
-- ============================================================================

/-- Annihilate `term N e * coefficients(1)` modulo `p^(k+1)` directly from `twistAgreement`
and base-level parity on `y` (no `compat` or `atNeg` hypotheses). -/
theorem OnClasses.dvd_term_mul_at_one_of_twistAgreement
    (y : ZB) (z : PTm 1)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (hom : OnClasses D x b l χ (pw p (succ k)))
    (hE : b.E = (traceToOrderProgram A one).enlarged.E)
    (he_b : b.e = (traceToOrderProgram A one).enlarged.e)
    (hd : b.d = (traceToOrderProgram A one).d)
    (hD : b.D = (traceToOrderProgram A one).enlarged.D)
    (pres : ClassPresentations D x b.E b.e b.d b.D l)
    (cong : b.ProductCongruence D x l)
    (agree : let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
             twistAgreement (coefficients A b χ) y N (pw p (succ k)) e w_v z ∈ theory D x)
    (hpar : dvd (pw p (succ k)) (zabs (y.val (monus N one) z + sign e * y.val one z))
              ∈ theory D x) :
    let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
    dvd (pw p (succ k)) (zabs (ZT.ofNat (term N e) * (coefficients A b χ).val one w_v))
      ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hE he_b hd hD pres cong
  ipra_derive [large, he, hp, hq, hh, hlev, agree, hpar, htests]
  exact term_mul_at_one_of_twistAgreement (coefficients A b χ) y _ z (succ k)
    large he hp hq hh hlev agree hpar htests

/-- Annihilate `term N e * y(1)` modulo `p^(k+1)` directly from `twistAgreement`
and base-level parity on `y`. -/
theorem OnClasses.dvd_term_mul_y_one_of_twistAgreement
    (y : ZB) (z : PTm 1)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (hom : OnClasses D x b l χ (pw p (succ k)))
    (hE : b.E = (traceToOrderProgram A one).enlarged.E)
    (he_b : b.e = (traceToOrderProgram A one).enlarged.e)
    (hd : b.d = (traceToOrderProgram A one).d)
    (hD : b.D = (traceToOrderProgram A one).enlarged.D)
    (pres : ClassPresentations D x b.E b.e b.d b.D l)
    (cong : b.ProductCongruence D x l)
    (agree : let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
             twistAgreement (coefficients A b χ) y N (pw p (succ k)) e w_v z ∈ theory D x)
    (hpar : dvd (pw p (succ k)) (zabs (y.val (monus N one) z + sign e * y.val one z))
              ∈ theory D x) :
    dvd (pw p (succ k)) (zabs (ZT.ofNat (term N e) * y.val one z)) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hE he_b hd hD pres cong
  ipra_derive [large, he, hp, hq, hh, hlev, agree, hpar, htests]
  exact term_mul_y_one_of_twistAgreement (coefficients A b χ) y _ z (succ k)
    large he hp hq hh hlev agree hpar htests

/-- Direct `pw p (succ k) ∣ term N e` from a `CyclicNormCharacter`, `twistAgreement`
against a base array `y`, base-level parity on `y`, and `p ∤ |y(1)|`. -/
theorem CyclicNormCharacter.dvd_term_of_twistAgreement_not_dvd
    (y : ZB) (z : PTm 1)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p (succ k)) F)
    (agree : let P := traceToOrderProgram A one
             let l := canonicalCharacterModulus P r
             let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
             twistAgreement (coefficients A (characterValues P l F) (characterReader P l F))
               y N (pw p (succ k)) e w_v z ∈ theory D x)
    (hpar : dvd (pw p (succ k)) (zabs (y.val (monus N one) z + sign e * y.val one z))
              ∈ theory D x)
    (hnd : neg (dvd p (zabs (y.val one z))) ∈ theory D x) :
    dvd (pw p (succ k)) (term N e) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  ipra_derive [large, he, hp, hq, hh, hlev, agree, hpar, htests, hnd]
  exact Voronoi.dvd_term_of_twistAgreement_not_dvd _ y _ z (succ k)
    large he hp (Common.one_le_succ k) hq hh hlev agree hpar htests hnd

/-- Direct `pw p (succ k) ∣ charge N t_hor` from a `CyclicNormCharacter`, `twistAgreement`
against a base array `y`, base-level parity on `y`, and `p ∤ |y(1)|`. -/
theorem CyclicNormCharacter.dvd_charge_of_twistAgreement_not_dvd
    (y : ZB) (z : PTm 1)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x) (het : lt e t_hor ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p (succ k)) F)
    (agree : let P := traceToOrderProgram A one
             let l := canonicalCharacterModulus P r
             let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
             twistAgreement (coefficients A (characterValues P l F) (characterReader P l F))
               y N (pw p (succ k)) e w_v z ∈ theory D x)
    (hpar : dvd (pw p (succ k)) (zabs (y.val (monus N one) z + sign e * y.val one z))
              ∈ theory D x)
    (hnd : neg (dvd p (zabs (y.val one z))) ∈ theory D x) :
    dvd (pw p (succ k)) (charge N t_hor) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  ipra_derive [large, he, het, hp, hq, hh, hlev, agree, hpar, htests, hnd]
  exact Voronoi.dvd_charge_of_twistAgreement_not_dvd _ y _ z (succ k)
    large he het hp (Common.one_le_succ k) hq hh hlev agree hpar htests hnd

/-- Direct `pw p (succ k) ∣ term N (2j+1)` from a `CyclicNormCharacter` satisfying an odd-power
constant congruence on units (zero `compat` and zero `atNeg`/`hpar` hypotheses). -/
theorem CyclicNormCharacter.dvd_term_of_odd_power_congr
    (c : ZT 1)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p (succ k)) F)
    (hcongr : let P := traceToOrderProgram A one
              let l := canonicalCharacterModulus P r
              let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
              let coeff := coefficients A (characterValues P l F) (characterReader P l F)
              Fm.all (lt (var 0) (Syn.shift (N * pw p (succ k))) ⟶
                (gcd (var 0) (Syn.shift (N * pw p (succ k))) ≐ one) ⟶
                dvd (Syn.shift (pw p (succ k)))
                  (zabs (ZT.ofNat (pw (var 0) (Syn.shift (two * j + one))) *
                    ⟨Syn.shift c.pos, Syn.shift c.neg⟩ -
                    coeff.val (var 0) (Syn.shift w_v)))) ∈ theory D x)
    (hnd : neg (dvd p (zabs c)) ∈ theory D x) :
    dvd (pw p (succ k)) (term N (two * j + one)) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  ipra_derive [large, hp, hq, hh, hlev, hcongr, htests, hnd]
  exact Voronoi.dvd_term_of_odd_power_congr _ _ (succ k) j c
    large hp (Common.one_le_succ k) hq hh hlev hcongr htests hnd

/-- Direct `pw p (succ k) ∣ charge N t_hor` from a `CyclicNormCharacter` satisfying an odd-power
constant congruence on units (zero `compat` and zero `atNeg`/`hpar` hypotheses). -/
theorem CyclicNormCharacter.dvd_charge_of_odd_power_congr
    (c : ZT 1)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x) (het : lt (two * j + one) t_hor ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p (succ k)) F)
    (hcongr : let P := traceToOrderProgram A one
              let l := canonicalCharacterModulus P r
              let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
              let coeff := coefficients A (characterValues P l F) (characterReader P l F)
              Fm.all (lt (var 0) (Syn.shift (N * pw p (succ k))) ⟶
                (gcd (var 0) (Syn.shift (N * pw p (succ k))) ≐ one) ⟶
                dvd (Syn.shift (pw p (succ k)))
                  (zabs (ZT.ofNat (pw (var 0) (Syn.shift (two * j + one))) *
                    ⟨Syn.shift c.pos, Syn.shift c.neg⟩ -
                    coeff.val (var 0) (Syn.shift w_v)))) ∈ theory D x)
    (hnd : neg (dvd p (zabs c)) ∈ theory D x) :
    dvd (pw p (succ k)) (charge N t_hor) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  ipra_derive [large, het, hp, hq, hh, hlev, hcongr, htests, hnd]
  exact Voronoi.dvd_charge_of_odd_power_congr _ _ (succ k) j c
    large het hp (Common.one_le_succ k) hq hh hlev hcongr htests hnd

-- ============================================================================
-- Section 3: Auxiliary-prime-free `SplitFamily` specializations
-- ============================================================================

private theorem oddPrimePower_dvd_level
    (hp : prime p ∈ theory D x) (hne : neg (p ≐ two) ∈ theory D x)
    (hpN : dvd p N ∈ theory D x) :
    dvd (primePowerModulus p (succ k)) (N * pw p (succ k)) ∈ theory D x := by
  ipra_derive [hp, hne, hpN]
  have hmod := primePowerModulus_eq_pow_odd (s := succ k) hne
  have hfac := eq_of_dvd' (Euler.N_pos hp.andE₁) hpN
  have hpos := Common.pos_of_one_le (primePowerModulus_one_le (s := succ k) hp)
  refine dvd_of_eq' hpos (w := quo N p) ?_
  exact (congrMul hfac (.eqRefl _)).eqTrans
    ((by ipra_ring : _ ⊢[PRAAx] p * quo N p * pw p (succ k) ≐ (p * pw p (succ k)) * quo N p).eqTrans
      (congrMul ((mul_comm p _).eqTrans ((pw_succ p (succ k)).eqSymm.eqTrans hmod.eqSymm)) (.eqRefl _)))

private theorem dyadicPower_dvd_level
    (hp2 : prime two ∈ theory D x) (h4N : dvd (two * two) N ∈ theory D x) :
    dvd (primePowerModulus two (succ k)) (N * pw two (succ k)) ∈ theory D x := by
  ipra_derive [hp2, h4N]
  have hmod : [prime two, dvd (two * two) N] ⊢[PRAAx]
      primePowerModulus two (succ k) ≐ (two * two) * pw two (succ k) :=
    LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.primePowerModulus_of_eq_two (.eqRefl two)
  have h4pos : [prime two, dvd (two * two) N] ⊢[PRAAx]
      (two * two : PTm 1) ≐ succ (pred (two * two)) :=
    Common.pos_of_one_le (by ipra_le!)
  have hfac := eq_of_dvd' h4pos h4N
  have hpos := Common.pos_of_one_le (primePowerModulus_one_le (s := succ k) hp2)
  refine dvd_of_eq' hpos (w := quo N (two * two)) ?_
  exact (congrMul hfac (.eqRefl _)).eqTrans
    ((by ipra_ring : _ ⊢[PRAAx] (two * two) * quo N (two * two) * pw two (succ k) ≐
        ((two * two) * pw two (succ k)) * quo N (two * two)).eqTrans
      (congrMul hmod.eqSymm (.eqRefl _)))

/-- Auxiliary-prime-free `pw p (succ k) ∣ term N e` from `twistAgreement` for any odd prime `p ∣ N`. -/
theorem SplitFamily.oddPrimePower_dvd_term_of_twistAgreement
    (y : ZB) (z : PTm 1)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x) (hne : neg (p ≐ two) ∈ theory D x)
    (hpN : dvd p N ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (agree : let M := N * pw p (succ k)
             let P := traceToOrderProgram A one
             let r := primePowerModulus p (succ k)
             let l := canonicalCharacterModulus P r
             let F := primePowerCharTag p (succ k)
             let w_v := parameters A G M (pw p (succ k))
             twistAgreement (coefficients A (characterValues P l F) (characterReader P l F))
               y N (pw p (succ k)) e w_v z ∈ theory D x)
    (hpar : dvd (pw p (succ k)) (zabs (y.val (monus N one) z + sign e * y.val one z))
              ∈ theory D x)
    (hnd : neg (dvd p (zabs (y.val one z))) ∈ theory D x) :
    dvd (pw p (succ k)) (term N e) ∈ theory D x := by
  have hM2 : le two (N * pw p (succ k)) ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hr1 : le one (primePowerModulus p (succ k)) ∈ theory D x :=
    ipra_fact [hp] => primePowerModulus_one_le hp
  have hom := SplitFamily.primePowerCharTag_cyclicNormCharacter family hM2 hp
    (oddPrimePower_dvd_level hp hne hpN)
  exact hom.dvd_term_of_twistAgreement_not_dvd y z cN large he hp family hr1 agree hpar hnd

/-- Auxiliary-prime-free `pw p (succ k) ∣ charge N t_hor` from `twistAgreement` for any odd prime `p ∣ N`. -/
theorem SplitFamily.oddPrimePower_dvd_charge_of_twistAgreement
    (y : ZB) (z : PTm 1)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x) (het : lt e t_hor ∈ theory D x)
    (hp : prime p ∈ theory D x) (hne : neg (p ≐ two) ∈ theory D x)
    (hpN : dvd p N ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (agree : let M := N * pw p (succ k)
             let P := traceToOrderProgram A one
             let r := primePowerModulus p (succ k)
             let l := canonicalCharacterModulus P r
             let F := primePowerCharTag p (succ k)
             let w_v := parameters A G M (pw p (succ k))
             twistAgreement (coefficients A (characterValues P l F) (characterReader P l F))
               y N (pw p (succ k)) e w_v z ∈ theory D x)
    (hpar : dvd (pw p (succ k)) (zabs (y.val (monus N one) z + sign e * y.val one z))
              ∈ theory D x)
    (hnd : neg (dvd p (zabs (y.val one z))) ∈ theory D x) :
    dvd (pw p (succ k)) (charge N t_hor) ∈ theory D x := by
  have hM2 : le two (N * pw p (succ k)) ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hr1 : le one (primePowerModulus p (succ k)) ∈ theory D x :=
    ipra_fact [hp] => primePowerModulus_one_le hp
  have hom := SplitFamily.primePowerCharTag_cyclicNormCharacter family hM2 hp
    (oddPrimePower_dvd_level hp hne hpN)
  exact hom.dvd_charge_of_twistAgreement_not_dvd y z cN large he het hp family hr1 agree hpar hnd

/-- Auxiliary-prime-free `pw two (succ k) ∣ term N e` from `twistAgreement` when `4 ∣ N`. -/
theorem SplitFamily.dyadicPower_dvd_term_of_twistAgreement
    (y : ZB) (z : PTm 1)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (h4N : dvd (two * two) N ∈ theory D x)
    (family : SplitFamily D x (N * pw two (succ k)) A G)
    (agree : let M := N * pw two (succ k)
             let P := traceToOrderProgram A one
             let r := primePowerModulus two (succ k)
             let l := canonicalCharacterModulus P r
             let F := primePowerCharTag two (succ k)
             let w_v := parameters A G M (pw two (succ k))
             twistAgreement (coefficients A (characterValues P l F) (characterReader P l F))
               y N (pw two (succ k)) e w_v z ∈ theory D x)
    (hpar : dvd (pw two (succ k)) (zabs (y.val (monus N one) z + sign e * y.val one z))
              ∈ theory D x)
    (hnd : neg (dvd two (zabs (y.val one z))) ∈ theory D x) :
    dvd (pw two (succ k)) (term N e) ∈ theory D x := by
  have hp2 : prime two ∈ theory D x := of_derivation .nil PhiLower.prime_two
  have hM2 : le two (N * pw two (succ k)) ∈ theory D x := (cN.mul_power (succ k) hp2).two_le
  have hr1 : le one (primePowerModulus two (succ k)) ∈ theory D x :=
    ipra_fact [hp2] => primePowerModulus_one_le hp2
  have hom := SplitFamily.primePowerCharTag_cyclicNormCharacter family hM2 hp2
    (dyadicPower_dvd_level hp2 h4N)
  exact hom.dvd_term_of_twistAgreement_not_dvd y z cN large he hp2 family hr1 agree hpar hnd

/-- Auxiliary-prime-free `pw two (succ k) ∣ charge N t_hor` from `twistAgreement` when `4 ∣ N`. -/
theorem SplitFamily.dyadicPower_dvd_charge_of_twistAgreement
    (y : ZB) (z : PTm 1)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x) (het : lt e t_hor ∈ theory D x)
    (h4N : dvd (two * two) N ∈ theory D x)
    (family : SplitFamily D x (N * pw two (succ k)) A G)
    (agree : let M := N * pw two (succ k)
             let P := traceToOrderProgram A one
             let r := primePowerModulus two (succ k)
             let l := canonicalCharacterModulus P r
             let F := primePowerCharTag two (succ k)
             let w_v := parameters A G M (pw two (succ k))
             twistAgreement (coefficients A (characterValues P l F) (characterReader P l F))
               y N (pw two (succ k)) e w_v z ∈ theory D x)
    (hpar : dvd (pw two (succ k)) (zabs (y.val (monus N one) z + sign e * y.val one z))
              ∈ theory D x)
    (hnd : neg (dvd two (zabs (y.val one z))) ∈ theory D x) :
    dvd (pw two (succ k)) (charge N t_hor) ∈ theory D x := by
  have hp2 : prime two ∈ theory D x := of_derivation .nil PhiLower.prime_two
  have hM2 : le two (N * pw two (succ k)) ∈ theory D x := (cN.mul_power (succ k) hp2).two_le
  have hr1 : le one (primePowerModulus two (succ k)) ∈ theory D x :=
    ipra_fact [hp2] => primePowerModulus_one_le hp2
  have hom := SplitFamily.primePowerCharTag_cyclicNormCharacter family hM2 hp2
    (dyadicPower_dvd_level hp2 h4N)
  exact hom.dvd_charge_of_twistAgreement_not_dvd y z cN large he het hp2 family hr1 agree hpar hnd

#print axioms crtCharTag_eq_zero
#print axioms crtCharTag_lt
#print axioms crtCharTag_add
#print axioms crtCharTag_at
#print axioms CyclicNormCharacter.crtCombine
#print axioms CyclicNormCharacter.crtCombine_card_le
#print axioms OnClasses.dvd_term_mul_at_one_of_twistAgreement
#print axioms OnClasses.dvd_term_mul_y_one_of_twistAgreement
#print axioms CyclicNormCharacter.dvd_term_of_twistAgreement_not_dvd
#print axioms CyclicNormCharacter.dvd_charge_of_twistAgreement_not_dvd
#print axioms CyclicNormCharacter.dvd_term_of_odd_power_congr
#print axioms CyclicNormCharacter.dvd_charge_of_odd_power_congr
#print axioms SplitFamily.oddPrimePower_dvd_term_of_twistAgreement
#print axioms SplitFamily.oddPrimePower_dvd_charge_of_twistAgreement
#print axioms SplitFamily.dyadicPower_dvd_term_of_twistAgreement
#print axioms SplitFamily.dyadicPower_dvd_charge_of_twistAgreement

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
