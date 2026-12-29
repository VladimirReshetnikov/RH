import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrincipalUnitLog
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.IntegralCyclePrimitiveCharacters

/-! # Prime-power cyclic norm characters from integral cycles and split families

Combines the unified prime-power additive character `primePowerCharTag p s`
(`PrincipalUnitLog`, covering **both** odd primes `p ≥ 3` and `p = 2`) with the
unconditional principal norm law `integralCycle_enlarged_principal_norm_rem_eq_one`
(`IntegralCyclePrincipalNormTag`, which holds for every divisor `r ∣ K`, including
prime powers) and `SplitFamily.integralCycle` (`IntegralCyclePrimitiveCharacters`).

This constructs unconditional `CyclicNormCharacter`, `OnClasses`, `card ≤ p^s`,
`representedQuotient`, `dvd_indexOrder`, and `Voronoi.primeZeros` instances on
`P.enlarged` and `(traceToOrderProgram A one).enlarged` with **zero** auxiliary
tame prime `q ≡ 1 (mod p^(k+1))`:

1. `primePowerCharTag_cyclicNormCharacter_of_principal_one`
2. `integralCycle_primePowerCharTag_{cyclicNormCharacter,onEnlargedValues,card_le}`
3. `Conductor.cyclotomicOrder_primePowerCharTag_{cyclicNormCharacter,onEnlargedValues}`
4. `SplitFamily.primePowerCharTag_{cyclicNormCharacter,onEnlargedValues,representedQuotient,dvd_indexOrder,primeZeros}`
5. Auxiliary-prime-free specializations on `SplitFamily D x (N * pw p (succ k)) A G`:
   - `SplitFamily.oddPrimePower_primeZeros_of_dvd` (when `p ∣ N`, `p` odd prime)
   - `SplitFamily.dyadicPower_primeZeros_of_dvd` (when `4 ∣ N`, `p = 2`)

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.RationalCyclicAction (integralCycle)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primePowerCharTag primePowerCharTag_at primePowerChar_congr_rem primePowerChar_lt
   primePowerChar_mul primePowerChar_one primePowerModulus primePowerModulus_eq_pow_odd
   primePowerModulus_one_le)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi (SplitFamily)
open LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
  (Conductor canonicalSplitPrime canonicalSplitQuotient
   integralCycle_enlarged_principal_norm_rem_eq_one)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {D : PRAModel} {x : D.V} {E d p s k K L M N U : PTm 1}
  {A : TraceOrder 1} {G : RowGenerator 1}

/-- Any order program whose principal norms coprime to `primePowerModulus p s`
are `≡ 1 (mod primePowerModulus p s)` turns `primePowerCharTag p s` into a
`CyclicNormCharacter` of order `p^s`. -/
theorem primePowerCharTag_cyclicNormCharacter_of_principal_one
    (hp : prime p ∈ theory D x)
    (hprin : ∀ {u}, (gcd (primePowerModulus p s) u ≐ one) ∈ theory D x →
      ElementNorm D x E d u →
      (rem u (primePowerModulus p s) ≐ rem one (primePowerModulus p s)) ∈ theory D x) :
    CyclicNormCharacter D x E d (primePowerModulus p s) (pw p s) (primePowerCharTag p s) where
  posR := ipra_fact [hp] => pw_one_le (le_trans Common.one_le_two hp.andE₁) s
  oneF := by
    rw [primePowerCharTag_at]
    exact ipra_fact [hp] => primePowerChar_one hp
  reducedF := fun _ => by
    rw [primePowerCharTag_at]
    exact ipra_fact [hp] => primePowerChar_lt hp
  addF := fun hu hv => by
    rw [primePowerCharTag_at, primePowerCharTag_at, primePowerCharTag_at]
    exact ipra_fact [hp, hu, hv] => primePowerChar_mul hp hu hv
  principalF := fun hu hn => by
    rw [primePowerCharTag_at]
    have hrem := hprin hu hn
    exact ipra_fact [hp, hrem] => (primePowerChar_congr_rem hrem).eqTrans (primePowerChar_one hp)

/-- Every `OrderProgram` carrying an `integralCycle` of period `K` yields an
unconditional `CyclicNormCharacter` of order `p^s` on `P.enlarged` for any prime `p`
(odd or `p = 2`) with `primePowerModulus p s ∣ K`. -/
theorem integralCycle_primePowerCharTag_cyclicNormCharacter
    (P : OrderProgram)
    (ordP : orderData P.E P.e P.d P.D ∈ theory D x)
    (hK : le one K ∈ theory D x)
    (hcyc : integralCycle P.E P.e U P.d K ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (hdvd : dvd (primePowerModulus p s) K ∈ theory D x) :
    CyclicNormCharacter D x P.enlarged.E P.enlarged.d
      (primePowerModulus p s) (pw p s) (primePowerCharTag p s) := by
  have hr1 : le one (primePowerModulus p s) ∈ theory D x :=
    ipra_fact [hp] => primePowerModulus_one_le hp
  exact primePowerCharTag_cyclicNormCharacter_of_principal_one hp fun hcop hn =>
    integralCycle_enlarged_principal_norm_rem_eq_one P ordP hK hr1 hdvd hcyc hcop hn

/-- Concrete `OnClasses` instance of order `p^s` from an `integralCycle` and
`primePowerCharTag p s`. -/
theorem integralCycle_primePowerCharTag_onEnlargedValues
    (P : OrderProgram)
    (ordP : orderData P.E P.e P.d P.D ∈ theory D x)
    (hK : le one K ∈ theory D x)
    (hcyc : integralCycle P.E P.e U P.d K ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (hdvd : dvd (primePowerModulus p s) K ∈ theory D x) :
    let r := primePowerModulus p s
    OnClasses D x
      (characterValues P (canonicalCharacterModulus P r) (primePowerCharTag p s))
      (canonicalCharacterModulus P r)
      (characterReader P (canonicalCharacterModulus P r) (primePowerCharTag p s)) (pw p s) := by
  have hr1 : le one (primePowerModulus p s) ∈ theory D x :=
    ipra_fact [hp] => primePowerModulus_one_le hp
  exact (integralCycle_primePowerCharTag_cyclicNormCharacter P ordP hK hcyc hp hdvd).onEnlargedValues_canonical
    ordP hr1

/-- Cardinality bound `card ≤ p^s` for the `integralCycle` prime-power character quotient. -/
theorem integralCycle_primePowerCharTag_card_le
    (P : OrderProgram)
    (ordP : orderData P.E P.e P.d P.D ∈ theory D x)
    (hK : le one K ∈ theory D x)
    (hcyc : integralCycle P.E P.e U P.d K ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (hdvd : dvd (primePowerModulus p s) K ∈ theory D x) :
    let r := primePowerModulus p s
    le (characterValues P (canonicalCharacterModulus P r) (primePowerCharTag p s)).card (pw p s)
      ∈ theory D x := by
  have hr1 : le one (primePowerModulus p s) ∈ theory D x :=
    ipra_fact [hp] => primePowerModulus_one_le hp
  exact (integralCycle_primePowerCharTag_cyclicNormCharacter P ordP hK hcyc hp hdvd).card_le_canonical
    ordP hr1

/-- Unconditional `CyclicNormCharacter` of order `p^s` on `(cyclotomicOrder L).enlarged`
for any prime `p` with `primePowerModulus p s ∣ L`. -/
theorem Conductor.cyclotomicOrder_primePowerCharTag_cyclicNormCharacter
    (c : Conductor D x L)
    (hp : prime p ∈ theory D x)
    (hdvd : dvd (primePowerModulus p s) L ∈ theory D x) :
    CyclicNormCharacter D x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d
      (primePowerModulus p s) (pw p s) (primePowerCharTag p s) := by
  have hL : le one L ∈ theory D x := ipra_fact [h2 := c.two_le] => le_trans Common.one_le_two h2
  have ord_L := c.cyclotomic_order
  have cyc := c.primitive_cycle (Foundations.GeneratedModels.of_derivation .nil (dvd_refl L))
  exact integralCycle_primePowerCharTag_cyclicNormCharacter (cyclotomicOrder L) ord_L hL cyc hp hdvd

/-- Unconditional `OnClasses` instance of order `p^s` on `(cyclotomicOrder L).enlarged`
for any prime `p` with `primePowerModulus p s ∣ L`. -/
theorem Conductor.cyclotomicOrder_primePowerCharTag_onEnlargedValues
    (c : Conductor D x L)
    (hp : prime p ∈ theory D x)
    (hdvd : dvd (primePowerModulus p s) L ∈ theory D x) :
    let r := primePowerModulus p s
    OnClasses D x
      (characterValues (cyclotomicOrder L) (canonicalCharacterModulus (cyclotomicOrder L) r)
        (primePowerCharTag p s))
      (canonicalCharacterModulus (cyclotomicOrder L) r)
      (characterReader (cyclotomicOrder L) (canonicalCharacterModulus (cyclotomicOrder L) r)
        (primePowerCharTag p s)) (pw p s) := by
  have hL : le one L ∈ theory D x := ipra_fact [h2 := c.two_le] => le_trans Common.one_le_two h2
  have ord_L := c.cyclotomic_order
  have cyc := c.primitive_cycle (Foundations.GeneratedModels.of_derivation .nil (dvd_refl L))
  exact integralCycle_primePowerCharTag_onEnlargedValues (cyclotomicOrder L) ord_L hL cyc hp hdvd

/-- Unconditional `CyclicNormCharacter` of order `p^s` on `(traceToOrderProgram A one).enlarged`
from any `SplitFamily D x M A G` (`2 ≤ M`) with `primePowerModulus p s ∣ M`. -/
theorem SplitFamily.primePowerCharTag_cyclicNormCharacter
    (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (hdvd : dvd (primePowerModulus p s) M ∈ theory D x) :
    let P := traceToOrderProgram A one
    CyclicNormCharacter D x P.enlarged.E P.enlarged.d
      (primePowerModulus p s) (pw p s) (primePowerCharTag p s) := by
  have hM1 : le one M ∈ theory D x := ipra_fact [hM] => le_trans Common.one_le_two hM
  exact integralCycle_primePowerCharTag_cyclicNormCharacter (traceToOrderProgram A one)
    (traceToOrderProgram_mem_orderData family.index) hM1 (SplitFamily.integralCycle family hM)
    hp hdvd

/-- Unconditional `OnClasses` instance of order `p^s` from any `SplitFamily D x M A G`
with `primePowerModulus p s ∣ M`. -/
theorem SplitFamily.primePowerCharTag_onEnlargedValues
    (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (hdvd : dvd (primePowerModulus p s) M ∈ theory D x) :
    let P := traceToOrderProgram A one
    let r := primePowerModulus p s
    let l := canonicalCharacterModulus P r
    OnClasses D x (characterValues P l (primePowerCharTag p s)) l
      (characterReader P l (primePowerCharTag p s)) (pw p s) := by
  have hM1 : le one M ∈ theory D x := ipra_fact [hM] => le_trans Common.one_le_two hM
  exact integralCycle_primePowerCharTag_onEnlargedValues (traceToOrderProgram A one)
    (traceToOrderProgram_mem_orderData family.index) hM1 (SplitFamily.integralCycle family hM)
    hp hdvd

/-- Represented quotient on a `SplitFamily` from `primePowerCharTag p s`. -/
theorem SplitFamily.primePowerCharTag_representedQuotient
    (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (hdvd : dvd (primePowerModulus p s) M ∈ theory D x) :
    let P := traceToOrderProgram A one
    let r := primePowerModulus p s
    A.representedQuotient one
      (characterValues P (canonicalCharacterModulus P r) (primePowerCharTag p s)).card D x := by
  have hr1 : le one (primePowerModulus p s) ∈ theory D x :=
    ipra_fact [hp] => primePowerModulus_one_le hp
  exact (SplitFamily.primePowerCharTag_cyclicNormCharacter family hM hp hdvd).representedQuotient
    family.index hr1

/-- The prime-power character quotient cardinality divides `A.indexOrder one`. -/
theorem SplitFamily.primePowerCharTag_dvd_indexOrder
    (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (hdvd : dvd (primePowerModulus p s) M ∈ theory D x) :
    let P := traceToOrderProgram A one
    let r := primePowerModulus p s
    dvd (characterValues P (canonicalCharacterModulus P r) (primePowerCharTag p s)).card
      (A.indexOrder one) ∈ theory D x := by
  have hr1 : le one (primePowerModulus p s) ∈ theory D x :=
    ipra_fact [hp] => primePowerModulus_one_le hp
  exact (SplitFamily.primePowerCharTag_cyclicNormCharacter family hM hp hdvd).dvd_indexOrder
    family.index hr1

/-- Unconditional `Voronoi.primeZeros` of order `pw p (succ k)` from any
`SplitFamily D x M A G` (`2 ≤ M`) with `primePowerModulus p (succ k) ∣ M`,
requiring **no** auxiliary prime `r ≡ 1 (mod p^(k+1))`. -/
theorem SplitFamily.primePowerCharTag_primeZeros
    (c₀ : PTm 1) (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (hdvd : dvd (primePowerModulus p (succ k)) M ∈ theory D x) :
    let P := traceToOrderProgram A one
    let r := primePowerModulus p (succ k)
    let l := canonicalCharacterModulus P r
    let b := characterValues P l (primePowerCharTag p (succ k))
    let χ := characterReader P l (primePowerCharTag p (succ k))
    Voronoi.primeZeros (coefficients A b χ) (canonicalSplitPrime M A) (canonicalSplitQuotient M A)
      M (pw p (succ k)) c₀ (parameters A G M (pw p (succ k))) ∈ theory D x := by
  have hr1 : le one (primePowerModulus p (succ k)) ∈ theory D x :=
    ipra_fact [hp] => primePowerModulus_one_le hp
  exact (SplitFamily.primePowerCharTag_cyclicNormCharacter family hM hp hdvd).primeZeros
    c₀ family hM hp hr1

/-- Auxiliary-prime-free `Voronoi.primeZeros` of order `p^(k+1)` for any odd prime `p ∣ N`
on `SplitFamily D x (N * pw p (succ k)) A G`. -/
theorem SplitFamily.oddPrimePower_primeZeros_of_dvd
    (cN : Conductor D x N)
    (hp : prime p ∈ theory D x) (hne : neg (p ≐ two) ∈ theory D x)
    (hpN : dvd p N ∈ theory D x)
    (family : SplitFamily D x (N * pw p (succ k)) A G) :
    let M := N * pw p (succ k)
    let P := traceToOrderProgram A one
    let r := primePowerModulus p (succ k)
    let l := canonicalCharacterModulus P r
    let b := characterValues P l (primePowerCharTag p (succ k))
    let χ := characterReader P l (primePowerCharTag p (succ k))
    Voronoi.primeZeros (coefficients A b χ) (canonicalSplitPrime M A) (canonicalSplitQuotient M A)
      M (pw p (succ k)) (VoronoiFactors.multiplier N p) (parameters A G M (pw p (succ k)))
      ∈ theory D x := by
  have hM2 : le two (N * pw p (succ k)) ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hdvd : dvd (primePowerModulus p (succ k)) (N * pw p (succ k)) ∈ theory D x := by
    ipra_derive [hp, hne, hpN]
    have hmod := primePowerModulus_eq_pow_odd (s := succ k) hne
    have hfac := eq_of_dvd' (Euler.N_pos hp.andE₁) hpN
    have hpos := Common.pos_of_one_le (primePowerModulus_one_le (s := succ k) hp)
    refine dvd_of_eq' hpos (w := quo N p) ?_
    exact (congrMul hfac (.eqRefl _)).eqTrans
      ((by ipra_ring : _ ⊢[PRAAx] p * quo N p * pw p (succ k) ≐ (p * pw p (succ k)) * quo N p).eqTrans
        (congrMul ((mul_comm p _).eqTrans ((pw_succ p (succ k)).eqSymm.eqTrans hmod.eqSymm)) (.eqRefl _)))
  exact SplitFamily.primePowerCharTag_primeZeros (VoronoiFactors.multiplier N p) family hM2 hp hdvd

/-- Auxiliary-prime-free `Voronoi.primeZeros` of order `2^(k+1)` when `4 ∣ N`
on `SplitFamily D x (N * pw two (succ k)) A G`. -/
theorem SplitFamily.dyadicPower_primeZeros_of_dvd
    (cN : Conductor D x N)
    (h4N : dvd (two * two) N ∈ theory D x)
    (family : SplitFamily D x (N * pw two (succ k)) A G) :
    let M := N * pw two (succ k)
    let P := traceToOrderProgram A one
    let r := primePowerModulus two (succ k)
    let l := canonicalCharacterModulus P r
    let b := characterValues P l (primePowerCharTag two (succ k))
    let χ := characterReader P l (primePowerCharTag two (succ k))
    Voronoi.primeZeros (coefficients A b χ) (canonicalSplitPrime M A) (canonicalSplitQuotient M A)
      M (pw two (succ k)) (VoronoiFactors.multiplier N two) (parameters A G M (pw two (succ k)))
      ∈ theory D x := by
  have hp2 : prime two ∈ theory D x :=
    Foundations.GeneratedModels.of_derivation .nil PhiLower.prime_two
  have hM2 : le two (N * pw two (succ k)) ∈ theory D x := (cN.mul_power (succ k) hp2).two_le
  have hdvd : dvd (primePowerModulus two (succ k)) (N * pw two (succ k)) ∈ theory D x := by
    ipra_derive [hp2, h4N]
    have hmod : [prime two, dvd (two * two) N] ⊢[PRAAx]
        primePowerModulus two (succ k) ≐ (two * two) * pw two (succ k) :=
      LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.primePowerModulus_of_eq_two (.eqRefl two)
    have h4pos : [prime two, dvd (two * two) N] ⊢[PRAAx] (two * two : PTm 1) ≐ succ (pred (two * two)) :=
      Common.pos_of_one_le (by ipra_le!)
    have hfac := eq_of_dvd' h4pos h4N
    have hpos := Common.pos_of_one_le (primePowerModulus_one_le (s := succ k) hp2)
    refine dvd_of_eq' hpos (w := quo N (two * two)) ?_
    exact (congrMul hfac (.eqRefl _)).eqTrans
      ((by ipra_ring : _ ⊢[PRAAx] (two * two) * quo N (two * two) * pw two (succ k) ≐
          ((two * two) * pw two (succ k)) * quo N (two * two)).eqTrans
        (congrMul hmod.eqSymm (.eqRefl _)))
  exact SplitFamily.primePowerCharTag_primeZeros (VoronoiFactors.multiplier N two) family hM2 hp2 hdvd

#print axioms primePowerCharTag_cyclicNormCharacter_of_principal_one
#print axioms integralCycle_primePowerCharTag_cyclicNormCharacter
#print axioms integralCycle_primePowerCharTag_onEnlargedValues
#print axioms integralCycle_primePowerCharTag_card_le
#print axioms Conductor.cyclotomicOrder_primePowerCharTag_cyclicNormCharacter
#print axioms Conductor.cyclotomicOrder_primePowerCharTag_onEnlargedValues
#print axioms SplitFamily.primePowerCharTag_cyclicNormCharacter
#print axioms SplitFamily.primePowerCharTag_onEnlargedValues
#print axioms SplitFamily.primePowerCharTag_representedQuotient
#print axioms SplitFamily.primePowerCharTag_dvd_indexOrder
#print axioms SplitFamily.primePowerCharTag_primeZeros
#print axioms SplitFamily.oddPrimePower_primeZeros_of_dvd
#print axioms SplitFamily.dyadicPower_primeZeros_of_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
