import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CompositeCyclicCharacters
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiTwistCompatibleImage
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimePowerNormCharacters

/-! # Cyclic character combinators and cocycle-free twist/charge divisibility

Combines:
- `CompositeCyclicCharacters` (`quotientCharTag`, `scaleCharTag`, `addCharTag`)
- `VoronoiTwistCompatibleImage` (`term_mul_at_one_of_twistCompatible`,
  `dvd_term_of_twistCompatible_not_dvd`, `dvd_charge_of_twistCompatible_not_dvd`,
  `dvd_term_of_twistCompatible_lt_pow`, `dvd_charge_of_twistCompatible_lt_pow`)
- `PrimePowerNormCharacters` (`SplitFamily.oddPrimePower_primeZeros_of_dvd`,
  `SplitFamily.dyadicPower_primeZeros_of_dvd`)

to obtain:
1. `CyclicNormCharacter.quotient`, `CyclicNormCharacter.scale`, `CyclicNormCharacter.add`.
2. Exact natural reading `coefficients_zabs_eq` and automatic `< R` bound
   `OnClasses.coefficients_zabs_lt` / `CyclicNormCharacter.coefficients_zabs_lt`.
3. Cocycle-free and `atOne`-free `term` / `charge` divisibilities:
   - `OnClasses.dvd_term_mul_at_one`, `CyclicNormCharacter.dvd_term_mul_at_one`
   - `CyclicNormCharacter.dvd_term_of_at_one_not_dvd`,
     `CyclicNormCharacter.dvd_charge_of_at_one_not_dvd`
   - `CyclicNormCharacter.dvd_term_of_at_one_pos`,
     `CyclicNormCharacter.dvd_charge_of_at_one_pos`
4. Auxiliary-prime-free specializations on `SplitFamily`:
   - `SplitFamily.oddPrimePower_dvd_term_of_dvd` (odd prime `p ∣ N`)
   - `SplitFamily.dyadicPower_dvd_term_of_dvd` (`4 ∣ N`, `p = 2`)

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.RationalBoundedInputs (capacity projectorLabel reader)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (quotientCharTag quotientCharTag_at quotientCharTag_one quotientCharTag_lt
   quotientCharTag_congr quotientCharTag_add
   scaleCharTag scaleCharTag_at scaleCharTag_one scaleCharTag_lt
   scaleCharTag_congr scaleCharTag_add
   addCharTag addCharTag_at addCharTag_one addCharTag_lt
   addCharTag_congr addCharTag_add
   primePowerCharTag primePowerModulus primePowerModulus_eq_pow_odd
   primePowerModulus_one_le twistCompatible)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi (placeSelector)
open LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix (term charge)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
  (SplitFamily placeData placeReader placeReader_at
   term_mul_at_one_of_twistCompatible
   dvd_term_of_twistCompatible_not_dvd dvd_charge_of_twistCompatible_not_dvd
   dvd_term_of_twistCompatible_lt_pow dvd_charge_of_twistCompatible_lt_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors (multiplier)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs zabs_ofNat)

variable {D : PRAModel} {x : D.V} {E d r r₁ r₂ R d₀ c l M N e t_hor p k j : PTm 1}
  {F F₁ F₂ χ : PTm 2} {b : ClassImage} {A : TraceOrder 1} {G : RowGenerator 1}

-- ============================================================================
-- Section 1: Combinators on `CyclicNormCharacter`
-- ============================================================================

/-- Reduce a `CyclicNormCharacter` modulo any divisor `d₀ ∣ R` (`1 ≤ d₀`). -/
theorem CyclicNormCharacter.quotient
    (hom : CyclicNormCharacter D x E d r R F)
    (hd1 : le one d₀ ∈ theory D x)
    (hdvd : dvd d₀ R ∈ theory D x) :
    CyclicNormCharacter D x E d r d₀ (quotientCharTag F d₀) where
  posR := hd1
  oneF := by
    rw [quotientCharTag_at]
    exact ipra_fact [h1 := hom.oneF] => quotientCharTag_one h1
  reducedF := fun _ => by
    rw [quotientCharTag_at]
    exact ipra_fact [hd1] => quotientCharTag_lt hd1
  addF := fun hu hv => by
    rw [quotientCharTag_at, quotientCharTag_at, quotientCharTag_at]
    exact ipra_fact [hdvd, hadd := hom.addF hu hv] => quotientCharTag_add hdvd hadd
  principalF := fun hu hn => by
    rw [quotientCharTag_at]
    exact ipra_fact [hp := hom.principalF hu hn] => (rem_of_eq hp).eqTrans (rem_zero d₀)

/-- Scale a `CyclicNormCharacter` by a natural scalar `c` modulo `R`. -/
theorem CyclicNormCharacter.scale
    (hom : CyclicNormCharacter D x E d r R F) (c : PTm 1) :
    CyclicNormCharacter D x E d r R (scaleCharTag F c R) where
  posR := hom.posR
  oneF := by
    rw [scaleCharTag_at]
    exact ipra_fact [h1 := hom.oneF] => scaleCharTag_one h1
  reducedF := fun _ => by
    rw [scaleCharTag_at]
    exact ipra_fact [hR := hom.posR] => scaleCharTag_lt hR
  addF := fun hu hv => by
    rw [scaleCharTag_at, scaleCharTag_at, scaleCharTag_at]
    exact ipra_fact [hadd := hom.addF hu hv] => scaleCharTag_add hadd
  principalF := fun hu hn => by
    rw [scaleCharTag_at]
    exact ipra_fact [hp := hom.principalF hu hn] =>
      (rem_of_eq ((congrMul (.eqRefl c) hp).eqTrans (mul_zero c))).eqTrans (rem_zero R)

/-- Sum two `CyclicNormCharacter`s with the same output modulus `R`, defined on
units coprime to `r₁ * r₂`. -/
theorem CyclicNormCharacter.add
    (hom₁ : CyclicNormCharacter D x E d r₁ R F₁)
    (hom₂ : CyclicNormCharacter D x E d r₂ R F₂) :
    CyclicNormCharacter D x E d (r₁ * r₂) R (addCharTag F₁ F₂ R) where
  posR := hom₁.posR
  oneF := by
    rw [addCharTag_at]
    exact ipra_fact [h1 := hom₁.oneF, h2 := hom₂.oneF] => addCharTag_one h1 h2
  reducedF := fun _ => by
    rw [addCharTag_at]
    exact ipra_fact [hR := hom₁.posR] => addCharTag_lt hR
  addF := fun hu hv => by
    have hu1 : (gcd r₁ _ ≐ one) ∈ theory D x :=
      ipra_fact [hu] => Gcd.coprime_divisors hu (dvd_of_multiple (.eqRefl (r₁ * r₂))) (dvd_refl _)
    have hu2 : (gcd r₂ _ ≐ one) ∈ theory D x :=
      ipra_fact [hu] => Gcd.coprime_divisors hu (dvd_of_multiple (mul_comm r₁ r₂)) (dvd_refl _)
    have hv1 : (gcd r₁ _ ≐ one) ∈ theory D x :=
      ipra_fact [hv] => Gcd.coprime_divisors hv (dvd_of_multiple (.eqRefl (r₁ * r₂))) (dvd_refl _)
    have hv2 : (gcd r₂ _ ≐ one) ∈ theory D x :=
      ipra_fact [hv] => Gcd.coprime_divisors hv (dvd_of_multiple (mul_comm r₁ r₂)) (dvd_refl _)
    rw [addCharTag_at, addCharTag_at, addCharTag_at]
    exact ipra_fact [h1 := hom₁.addF hu1 hv1, h2 := hom₂.addF hu2 hv2] => addCharTag_add h1 h2
  principalF := fun hu hn => by
    have hu1 : (gcd r₁ _ ≐ one) ∈ theory D x :=
      ipra_fact [hu] => Gcd.coprime_divisors hu (dvd_of_multiple (.eqRefl (r₁ * r₂))) (dvd_refl _)
    have hu2 : (gcd r₂ _ ≐ one) ∈ theory D x :=
      ipra_fact [hu] => Gcd.coprime_divisors hu (dvd_of_multiple (mul_comm r₁ r₂)) (dvd_refl _)
    rw [addCharTag_at]
    exact ipra_fact [h1 := hom₁.principalF hu1 hn, h2 := hom₂.principalF hu2 hn] =>
      (rem_of_eq ((congrAdd h1 h2).eqTrans (add_zero zero))).eqTrans (rem_zero R)

-- ============================================================================
-- Section 2: Exact natural reading and automatic `< R` bound of `coefficients`
-- ============================================================================

/-- Exact evaluation of `zabs ((coefficients A b χ).val i (parameters A G M R))`. -/
theorem coefficients_zabs_eq {Γ : List (Fm PTm 1)}
    (A : TraceOrder 1) (G : RowGenerator 1) (b : ClassImage) (χ : PTm 2) (M R i : PTm 1) :
    Γ ⊢[PRAAx]
      zabs ((coefficients A b χ).val i (parameters A G M R)) ≐
        inst2 χ (inst2 (placeReader (enlargedPairReader (traceToOrderProgram A one) b
          (capacity A.dim one))) i
          (placeData (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim A.E
            (capacity A.dim one) (var 0))) (var 0) := by
  simp only [coefficients, parameters, ZB.val, ZB.ofNat, LeanProofs.IPRA.SumTactics.inst2_zero]
  exact (zabs_ofNat _).eqTrans
    (place_at (enlargedPairReader (traceToOrderProgram A one) b (capacity A.dim one)) χ
      (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim A.E
      (capacity A.dim one) (var 0) R i)

/-- Every value of `coefficients A b χ` at `parameters A G M R` automatically satisfies
`zabs (...) < R` for any `OnClasses` character of order `R`. -/
theorem OnClasses.coefficients_zabs_lt
    (hom : OnClasses D x b l χ R)
    (family : SplitFamily D x M A G)
    (hE : b.E = (traceToOrderProgram A one).enlarged.E)
    (he : b.e = (traceToOrderProgram A one).enlarged.e)
    (hd : b.d = (traceToOrderProgram A one).d)
    (hD : b.D = (traceToOrderProgram A one).enlarged.D)
    (i : PTm 1) :
    lt (zabs ((coefficients A b χ).val i (parameters A G M R))) R ∈ theory D x := by
  have ord := traceToOrderProgram_mem_orderData family.index
  let f := enlargedPairReader (traceToOrderProgram A one) b (capacity A.dim one)
  have small : lt (inst2 χ (reader f (canonicalSplitPrime M A) A.E A.dim (capacity A.dim one)
      (placeSelector (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim i)
      (var 0)) (var 0)) R ∈ theory D x := by
    unfold reader projectorLabel
    exact hom.reader_lt hE he hd hD ord family.reduction _
  ipra_derive [small]
  refine lt_congr ?_ (.eqRefl R) small
  exact ((coefficients_zabs_eq A G b χ M R i).eqTrans
    (congrInst2 χ (placeReader_at f (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T
      A.dim A.E (capacity A.dim one) (var 0) i) (.eqRefl (var 0)))).eqSymm

/-- Every value of `coefficients` for a `CyclicNormCharacter` of order `R`
automatically satisfies `zabs (...) < R`. -/
theorem CyclicNormCharacter.coefficients_zabs_lt
    (family : SplitFamily D x M A G)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (i : PTm 1) :
    let P := traceToOrderProgram A one
    let l := canonicalCharacterModulus P r
    lt (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val i
      (parameters A G M R))) R ∈ theory D x := by
  let P := traceToOrderProgram A one
  have ord := traceToOrderProgram_mem_orderData family.index
  have hon := hom.onEnlargedValues_canonical ord hr1
  exact hon.coefficients_zabs_lt family rfl rfl rfl rfl i

-- ============================================================================
-- Section 3: Cocycle-free and `atOne`-free `term` / `charge` divisibility
-- ============================================================================

/-- Cocycle-free, `atOne`-free annihilation of `term N e * coefficients(1)` modulo `p^(k+1)`
from an `OnClasses` realization on a `SplitFamily` for `N * p^(k+1)`. -/
theorem OnClasses.dvd_term_mul_at_one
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
    (compat : let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
              twistCompatible (coefficients A b χ) N (pw p (succ k)) e w_v ∈ theory D x)
    (atNeg : let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
             dvd (pw p (succ k))
               (zabs ((coefficients A b χ).val (monus (N * pw p (succ k)) one) w_v +
                 (coefficients A b χ).val one w_v)) ∈ theory D x) :
    let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
    dvd (pw p (succ k)) (zabs (ZT.ofNat (term N e) * (coefficients A b χ).val one w_v))
      ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hE he_b hd hD pres cong
  ipra_derive [large, he, hp, hq, hh, hlev, compat, atNeg, htests]
  exact term_mul_at_one_of_twistCompatible (coefficients A b χ) _ (succ k)
    large he hp hq hh hlev compat atNeg htests

/-- Cocycle-free, `atOne`-free annihilation of `term N e * coefficients(1)` modulo `p^(k+1)`
from a `CyclicNormCharacter` of order `p^(k+1)`. -/
theorem CyclicNormCharacter.dvd_term_mul_at_one
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p (succ k)) F)
    (compat : let P := traceToOrderProgram A one
              let l := canonicalCharacterModulus P r
              let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
              twistCompatible (coefficients A (characterValues P l F) (characterReader P l F))
                N (pw p (succ k)) e w_v ∈ theory D x)
    (atNeg : let P := traceToOrderProgram A one
             let l := canonicalCharacterModulus P r
             let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
             dvd (pw p (succ k))
               (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
                   (monus (N * pw p (succ k)) one) w_v +
                 (coefficients A (characterValues P l F) (characterReader P l F)).val one w_v))
               ∈ theory D x) :
    let P := traceToOrderProgram A one
    let l := canonicalCharacterModulus P r
    let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
    dvd (pw p (succ k))
      (zabs (ZT.ofNat (term N e) *
        (coefficients A (characterValues P l F) (characterReader P l F)).val one w_v))
      ∈ theory D x := by
  let P := traceToOrderProgram A one
  let l := canonicalCharacterModulus P r
  have ord := traceToOrderProgram_mem_orderData family.index
  have pres := OrderProgram.enlarged_multiple (p := P) ord hr1
  have hr : dvd r l ∈ theory D x := of_derivation .nil (dvd_of_multiple (.eqRefl _))
  exact (hom.onEnlargedValues ord pres hr).dvd_term_mul_at_one cN large he hp family
    rfl rfl rfl rfl pres (hom.values_productCongruence ord pres hr) compat atNeg

/-- Direct `pw p (succ k) ∣ term N e` from a `CyclicNormCharacter` when `p ∤ |val(1)|`. -/
theorem CyclicNormCharacter.dvd_term_of_at_one_not_dvd
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p (succ k)) F)
    (compat : let P := traceToOrderProgram A one
              let l := canonicalCharacterModulus P r
              let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
              twistCompatible (coefficients A (characterValues P l F) (characterReader P l F))
                N (pw p (succ k)) e w_v ∈ theory D x)
    (atNeg : let P := traceToOrderProgram A one
             let l := canonicalCharacterModulus P r
             let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
             dvd (pw p (succ k))
               (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
                   (monus (N * pw p (succ k)) one) w_v +
                 (coefficients A (characterValues P l F) (characterReader P l F)).val one w_v))
               ∈ theory D x)
    (hnd : let P := traceToOrderProgram A one
           let l := canonicalCharacterModulus P r
           let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
           neg (dvd p (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
             one w_v))) ∈ theory D x) :
    dvd (pw p (succ k)) (term N e) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  ipra_derive [large, he, hp, hq, hh, hlev, compat, atNeg, htests, hnd]
  exact dvd_term_of_twistCompatible_not_dvd _ _ (succ k) large he hp hq hh hlev compat atNeg htests hnd

/-- Direct `pw p (succ k) ∣ charge N t_hor` from a `CyclicNormCharacter` when `p ∤ |val(1)|`. -/
theorem CyclicNormCharacter.dvd_charge_of_at_one_not_dvd
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x) (het : lt e t_hor ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p (succ k)) F)
    (compat : let P := traceToOrderProgram A one
              let l := canonicalCharacterModulus P r
              let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
              twistCompatible (coefficients A (characterValues P l F) (characterReader P l F))
                N (pw p (succ k)) e w_v ∈ theory D x)
    (atNeg : let P := traceToOrderProgram A one
             let l := canonicalCharacterModulus P r
             let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
             dvd (pw p (succ k))
               (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
                   (monus (N * pw p (succ k)) one) w_v +
                 (coefficients A (characterValues P l F) (characterReader P l F)).val one w_v))
               ∈ theory D x)
    (hnd : let P := traceToOrderProgram A one
           let l := canonicalCharacterModulus P r
           let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
           neg (dvd p (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
             one w_v))) ∈ theory D x) :
    dvd (pw p (succ k)) (charge N t_hor) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  ipra_derive [large, he, het, hp, hq, hh, hlev, compat, atNeg, htests, hnd]
  exact dvd_charge_of_twistCompatible_not_dvd _ _ (succ k) large he het hp hq hh hlev compat atNeg
    htests hnd

/-- Direct `p ∣ term N e` from mere nonvanishing `1 ≤ |val(1)|`, using the automatic
bound `|val(1)| < p^(k+1)` from `CyclicNormCharacter.coefficients_zabs_lt`. -/
theorem CyclicNormCharacter.dvd_term_of_at_one_pos
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p (succ k)) F)
    (compat : let P := traceToOrderProgram A one
              let l := canonicalCharacterModulus P r
              let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
              twistCompatible (coefficients A (characterValues P l F) (characterReader P l F))
                N (pw p (succ k)) e w_v ∈ theory D x)
    (atNeg : let P := traceToOrderProgram A one
             let l := canonicalCharacterModulus P r
             let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
             dvd (pw p (succ k))
               (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
                   (monus (N * pw p (succ k)) one) w_v +
                 (coefficients A (characterValues P l F) (characterReader P l F)).val one w_v))
               ∈ theory D x)
    (hpos : let P := traceToOrderProgram A one
            let l := canonicalCharacterModulus P r
            let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
            le one (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
              one w_v)) ∈ theory D x) :
    dvd p (term N e) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  have hlt := hom.coefficients_zabs_lt family hr1 one
  ipra_derive [large, he, hp, hq, hh, hlev, compat, atNeg, htests, hpos, hlt]
  have hd := dvd_term_of_twistCompatible_lt_pow _ _ (succ k) k large he hp hq hh hlev compat atNeg
    htests hpos hlt
  exact dvd_congr_left ((congrAp2 powF ((Common.monus_succ_of_le (le_refl k)).eqTrans (congrSucc (monus_self k))) (.eqRefl p)).eqTrans (pw_one p)) hd

/-- Direct `p ∣ charge N t_hor` from mere nonvanishing `1 ≤ |val(1)|`, using the automatic
bound `|val(1)| < p^(k+1)` from `CyclicNormCharacter.coefficients_zabs_lt`. -/
theorem CyclicNormCharacter.dvd_charge_of_at_one_pos
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x) (het : lt e t_hor ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p (succ k)) F)
    (compat : let P := traceToOrderProgram A one
              let l := canonicalCharacterModulus P r
              let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
              twistCompatible (coefficients A (characterValues P l F) (characterReader P l F))
                N (pw p (succ k)) e w_v ∈ theory D x)
    (atNeg : let P := traceToOrderProgram A one
             let l := canonicalCharacterModulus P r
             let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
             dvd (pw p (succ k))
               (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
                   (monus (N * pw p (succ k)) one) w_v +
                 (coefficients A (characterValues P l F) (characterReader P l F)).val one w_v))
               ∈ theory D x)
    (hpos : let P := traceToOrderProgram A one
            let l := canonicalCharacterModulus P r
            let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
            le one (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
              one w_v)) ∈ theory D x) :
    dvd p (charge N t_hor) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  have hlt := hom.coefficients_zabs_lt family hr1 one
  ipra_derive [large, he, het, hp, hq, hh, hlev, compat, atNeg, htests, hpos, hlt]
  have hd := dvd_charge_of_twistCompatible_lt_pow _ _ (succ k) k large he het hp hq hh hlev compat
    atNeg htests hpos hlt
  exact dvd_congr_left ((congrAp2 powF ((Common.monus_succ_of_le (le_refl k)).eqTrans (congrSucc (monus_self k))) (.eqRefl p)).eqTrans (pw_one p)) hd

-- ============================================================================
-- Section 4: Auxiliary-prime-free specializations on `SplitFamily`
-- ============================================================================

/-- Auxiliary-prime-free `pw p (succ k) ∣ term N e` for any odd prime `p ∣ N` on
`SplitFamily D x (N * pw p (succ k)) A G`. -/
theorem SplitFamily.oddPrimePower_dvd_term_of_dvd
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x) (hne : neg (p ≐ two) ∈ theory D x)
    (hpN : dvd p N ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (compat : let M := N * pw p (succ k)
              let P := traceToOrderProgram A one
              let r := primePowerModulus p (succ k)
              let l := canonicalCharacterModulus P r
              let F := primePowerCharTag p (succ k)
              let w_v := parameters A G M (pw p (succ k))
              twistCompatible (coefficients A (characterValues P l F) (characterReader P l F))
                N (pw p (succ k)) e w_v ∈ theory D x)
    (atNeg : let M := N * pw p (succ k)
             let P := traceToOrderProgram A one
             let r := primePowerModulus p (succ k)
             let l := canonicalCharacterModulus P r
             let F := primePowerCharTag p (succ k)
             let w_v := parameters A G M (pw p (succ k))
             dvd (pw p (succ k))
               (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
                   (monus M one) w_v +
                 (coefficients A (characterValues P l F) (characterReader P l F)).val one w_v))
               ∈ theory D x)
    (hnd : let M := N * pw p (succ k)
           let P := traceToOrderProgram A one
           let r := primePowerModulus p (succ k)
           let l := canonicalCharacterModulus P r
           let F := primePowerCharTag p (succ k)
           let w_v := parameters A G M (pw p (succ k))
           neg (dvd p (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
             one w_v))) ∈ theory D x) :
    dvd (pw p (succ k)) (term N e) ∈ theory D x := by
  have hM2 : le two (N * pw p (succ k)) ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hr1 : le one (primePowerModulus p (succ k)) ∈ theory D x :=
    ipra_fact [hp] => primePowerModulus_one_le hp
  have hdvd : dvd (primePowerModulus p (succ k)) (N * pw p (succ k)) ∈ theory D x := by
    ipra_derive [hp, hne, hpN]
    have hmod := primePowerModulus_eq_pow_odd (s := succ k) hne
    have hfac := eq_of_dvd' (Euler.N_pos hp.andE₁) hpN
    have hpos := Common.pos_of_one_le (primePowerModulus_one_le (s := succ k) hp)
    refine dvd_of_eq' hpos (w := quo N p) ?_
    exact (congrMul hfac (.eqRefl _)).eqTrans
      ((by ipra_ring : _ ⊢[PRAAx] p * quo N p * pw p (succ k) ≐ (p * pw p (succ k)) * quo N p).eqTrans
        (congrMul ((mul_comm p _).eqTrans ((pw_succ p (succ k)).eqSymm.eqTrans hmod.eqSymm)) (.eqRefl _)))
  have hom := SplitFamily.primePowerCharTag_cyclicNormCharacter family hM2 hp hdvd
  exact hom.dvd_term_of_at_one_not_dvd cN large he hp family hr1 compat atNeg hnd

/-- Auxiliary-prime-free `pw two (succ k) ∣ term N e` when `4 ∣ N` on
`SplitFamily D x (N * pw two (succ k)) A G`. -/
theorem SplitFamily.dyadicPower_dvd_term_of_dvd
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (h4N : dvd (two * two) N ∈ theory D x)
    (family : SplitFamily D x (N * pw two (succ k)) A G)
    (compat : let M := N * pw two (succ k)
              let P := traceToOrderProgram A one
              let r := primePowerModulus two (succ k)
              let l := canonicalCharacterModulus P r
              let F := primePowerCharTag two (succ k)
              let w_v := parameters A G M (pw two (succ k))
              twistCompatible (coefficients A (characterValues P l F) (characterReader P l F))
                N (pw two (succ k)) e w_v ∈ theory D x)
    (atNeg : let M := N * pw two (succ k)
             let P := traceToOrderProgram A one
             let r := primePowerModulus two (succ k)
             let l := canonicalCharacterModulus P r
             let F := primePowerCharTag two (succ k)
             let w_v := parameters A G M (pw two (succ k))
             dvd (pw two (succ k))
               (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
                   (monus M one) w_v +
                 (coefficients A (characterValues P l F) (characterReader P l F)).val one w_v))
               ∈ theory D x)
    (hnd : let M := N * pw two (succ k)
           let P := traceToOrderProgram A one
           let r := primePowerModulus two (succ k)
           let l := canonicalCharacterModulus P r
           let F := primePowerCharTag two (succ k)
           let w_v := parameters A G M (pw two (succ k))
           neg (dvd two (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
             one w_v))) ∈ theory D x) :
    dvd (pw two (succ k)) (term N e) ∈ theory D x := by
  have hp2 : prime two ∈ theory D x := of_derivation .nil PhiLower.prime_two
  have hM2 : le two (N * pw two (succ k)) ∈ theory D x := (cN.mul_power (succ k) hp2).two_le
  have hr1 : le one (primePowerModulus two (succ k)) ∈ theory D x :=
    ipra_fact [hp2] => primePowerModulus_one_le hp2
  have hdvd : dvd (primePowerModulus two (succ k)) (N * pw two (succ k)) ∈ theory D x := by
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
  have hom := SplitFamily.primePowerCharTag_cyclicNormCharacter family hM2 hp2 hdvd
  exact hom.dvd_term_of_at_one_not_dvd cN large he hp2 family hr1 compat atNeg hnd

#print axioms CyclicNormCharacter.quotient
#print axioms CyclicNormCharacter.scale
#print axioms CyclicNormCharacter.add
#print axioms coefficients_zabs_eq
#print axioms OnClasses.coefficients_zabs_lt
#print axioms CyclicNormCharacter.coefficients_zabs_lt
#print axioms OnClasses.dvd_term_mul_at_one
#print axioms CyclicNormCharacter.dvd_term_mul_at_one
#print axioms CyclicNormCharacter.dvd_term_of_at_one_not_dvd
#print axioms CyclicNormCharacter.dvd_charge_of_at_one_not_dvd
#print axioms CyclicNormCharacter.dvd_term_of_at_one_pos
#print axioms CyclicNormCharacter.dvd_charge_of_at_one_pos
#print axioms SplitFamily.oddPrimePower_dvd_term_of_dvd
#print axioms SplitFamily.dyadicPower_dvd_term_of_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
