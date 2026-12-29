import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerCharacterKernel
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiTwistValuationBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicCharacterAgreementDivisibility

/-! # Prime-power character tower readings and cyclic Voronoi valuation ceilings

Combines:
- `PrimePowerCharacterKernel` (`primePowerChar_tower_le`,
  `dvd_primePowerModulus_of_le`)
- `VoronoiTwistValuationBounds` (`termValBound`,
  `exponent_le_of_twistAgreement_not_dvd`,
  `charge_val_lower_of_twistAgreement_not_dvd`,
  `dvd_y_one_of_twistAgreement_above_bound`,
  `dvd_const_of_odd_power_congr_above_bound`)
- `CyclicCharacterAgreementDivisibility` (`CyclicNormCharacter`,
  `SplitFamily.primePowerCharTag_cyclicNormCharacter`)

to provide:
1. Tower compatibility on tags, class images, and `SplitFamily` coefficients:
   - `primePowerCharTag_quotient_eq`
   - `characterValues_primePower_tower_read`
   - `SplitFamily.coefficients_primePower_tower_rem`
2. Valuation ceilings and constructive above-threshold forcing for `CyclicNormCharacter`:
   - `CyclicNormCharacter.exponent_le_of_twistAgreement_not_dvd`
   - `CyclicNormCharacter.charge_val_lower_of_twistAgreement_not_dvd`
   - `CyclicNormCharacter.dvd_y_one_of_twistAgreement_above_bound`
   - `CyclicNormCharacter.dvd_const_of_odd_power_congr_above_bound`
3. Auxiliary-prime-free `SplitFamily` specializations for odd primes `p ∣ N` and `4 ∣ N`:
   - `SplitFamily.oddPrimePower_exponent_le_of_twistAgreement`
   - `SplitFamily.oddPrimePower_dvd_y_one_above_bound`
   - `SplitFamily.dyadicPower_exponent_le_of_twistAgreement`
   - `SplitFamily.dyadicPower_dvd_y_one_above_bound`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.RationalBoundedInputs
  (capacity accepted element localRow projectorLabel reader)
open LeanProofs.IPRA.Analysis.RationalResidueProjector (complement shiftedSquare)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (quotientCharTag quotientCharTag_at primePowerCharTag primePowerCharTag_at
   primePowerChar_tower_le primePowerModulus primePowerModulus_eq_pow_odd
   primePowerModulus_one_le coprime_prime_of_coprime_primePowerModulus
   dvd_primePowerModulus_of_le)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi (placeSelector)
open LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix (charge)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
  (SplitFamily placeReader_at termValBound twistAgreement)
open LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors (multiplier)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs)

-- ============================================================================
-- Section 1: Prime-power character tower compatibility
-- ============================================================================

/-- Reducing `primePowerCharTag p s` modulo `p^t` agrees with `primePowerCharTag p t`
on all units coprime to `p` whenever `t ≤ s`. -/
theorem primePowerCharTag_quotient_eq {Γ : List (Fm PTm 1)} {p t s u : PTm 1}
    (hp : Γ ⊢[PRAAx] prime p) (hle : Γ ⊢[PRAAx] le t s)
    (hu : Γ ⊢[PRAAx] gcd p u ≐ one) :
    Γ ⊢[PRAAx] inst2 (quotientCharTag (primePowerCharTag p s) (pw p t)) u (var 0) ≐
      inst2 (primePowerCharTag p t) u (var 0) := by
  rw [quotientCharTag_at, primePowerCharTag_at, primePowerCharTag_at]
  exact primePowerChar_tower_le hp hle hu

variable {D : PRAModel} {x : D.V} {P : OrderProgram} {r l a M Rs Rt i N e t_hor p t s k j : PTm 1}
  {F : PTm 2} {A : TraceOrder 1} {G : RowGenerator 1}

/-- On any active class `a` of `P.enlarged`, reading the `p^s`-character and reducing
modulo `p^t` matches reading the `p^t`-character directly (for `t ≤ s`). -/
theorem characterValues_primePower_tower_read
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (hp : prime p ∈ theory D x) (hle : le t s ∈ theory D x)
    (pres : ClassPresentations D x P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd (primePowerModulus p s) l ∈ theory D x)
    (ha : P.enlarged.Active D x a) :
    let Fs := primePowerCharTag p s
    let Ft := primePowerCharTag p t
    let bs := characterValues P l Fs
    let bt := characterValues P l Ft
    (rem (inst2 (characterReader P l Fs) (bs.label a) (var 0)) (pw p t) ≐
      inst2 (characterReader P l Ft) (bt.label a) (var 0)) ∈ theory D x := by
  intro Fs Ft bs bt
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D x :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  have rds := OrderProgram.image_read (p := P.enlarged) ordE (characterResidueTag P l Fs) ha
  have rdt := OrderProgram.image_read (p := P.enlarged) ordE (characterResidueTag P l Ft) ha
  have hcop_s := (pres.coprime ordE ha hr).1
  rw [show inst2 (characterResidueTag P l Fs) a (var 0) =
      inst2 Fs (classCofactor P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l a) (var 0) from
    classResidueTag_at _ _ _ _ _ _ _] at rds
  rw [show inst2 (characterResidueTag P l Ft) a (var 0) =
      inst2 Ft (classCofactor P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l a) (var 0) from
    classResidueTag_at _ _ _ _ _ _ _] at rdt
  rw [primePowerCharTag_at] at rds rdt
  ipra_derive [hp, hle, hcop_s, rds, rdt]
  have hcop_p := coprime_prime_of_coprime_primePowerModulus hcop_s
  exact (rem_of_eq rds).eqTrans ((primePowerChar_tower_le hp hle hcop_p).eqTrans rdt.eqSymm)

/-- Pointwise tower compatibility of `SplitFamily` coefficients: at every place index `i`,
reducing the `p^s`-coefficient magnitude modulo `p^t` yields the exact `p^t`-coefficient
magnitude (for any `t ≤ s` and any modulus tags `Rs, Rt`). -/
theorem SplitFamily.coefficients_primePower_tower_rem
    (family : SplitFamily D x M A G)
    (hp : prime p ∈ theory D x) (hle : le t s ∈ theory D x)
    (pres : let P := traceToOrderProgram A one
            ClassPresentations D x P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd (primePowerModulus p s) l ∈ theory D x)
    (Rs Rt i : PTm 1) :
    let P := traceToOrderProgram A one
    let Fs := primePowerCharTag p s
    let Ft := primePowerCharTag p t
    let cs := coefficients A (characterValues P l Fs) (characterReader P l Fs)
    let ct := coefficients A (characterValues P l Ft) (characterReader P l Ft)
    (rem (zabs (cs.val i (parameters A G M Rs))) (pw p t) ≐
      zabs (ct.val i (parameters A G M Rt))) ∈ theory D x := by
  intro P Fs Ft cs ct
  have ord : orderData P.E P.e P.d P.D ∈ theory D x :=
    traceToOrderProgram_mem_orderData family.index
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D x :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  let q := canonicalSplitPrime M A
  let h := canonicalSplitQuotient M A
  let C := capacity A.dim one
  let row := localRow q A.E A.dim C
    (shiftedSquare q (complement (placeSelector q h G.T A.dim i) A.dim) A.dim)
  obtain ⟨ix, gc⟩ := family.reduction.prepared row
  have ok : good (accepted P.E P.d C row) (norm P.E P.d (element P.E P.e P.d C row))
      ∈ theory D x := ipra_fact [gc] => gc.andE₁
  let cls := coprimeNormClass P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D
    (accepted P.E P.d C row)
    (embedEnlarged P.basis P.d P.denom (element P.E P.e P.d C row))
  have ha : P.enlarged.Active D x cls :=
    coprimeNormClass_active ordE (embedEnlarged_spec ord ix).1
      (ipra_fact [hn := embedEnlarged_norm ord ix, ok] => good_congr_right hn.eqSymm ok)
  have htow := characterValues_primePower_tower_read ord hp hle pres hr ha
  have read_eq : ∀ (F₀ : PTm 2) (R₀ : PTm 1),
      (zabs ((coefficients A (characterValues P l F₀) (characterReader P l F₀)).val i
        (parameters A G M R₀)) ≐
        inst2 (characterReader P l F₀) ((characterValues P l F₀).label cls) (var 0))
        ∈ theory D x := fun F₀ R₀ => by
    ipra_derive []
    exact (coefficients_zabs_eq A G (characterValues P l F₀) (characterReader P l F₀) M R₀ i).eqTrans
      (congrInst2 (characterReader P l F₀)
        ((placeReader_at (enlargedPairReader P (characterValues P l F₀) C) q h G.T A.dim A.E C
            (var 0) i).eqTrans
          (by unfold reader projectorLabel; rw [enlargedPairReader_at]; exact .eqRefl _))
        (.eqRefl (var 0)))
  have rs := read_eq Fs Rs
  have rt := read_eq Ft Rt
  ipra_derive [rs, htow, rt]
  exact (rem_of_eq rs).eqTrans (htow.eqTrans rt.eqSymm)

-- ============================================================================
-- Section 2: `CyclicNormCharacter` valuation ceilings and forcing
-- ============================================================================

/-- Valuation ceiling for a `CyclicNormCharacter` satisfying `twistAgreement` against `y`
with base-level parity and `p ∤ |y(1)|`. -/
theorem CyclicNormCharacter.exponent_le_of_twistAgreement_not_dvd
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
    le (succ k) (termValBound N e) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  ipra_derive [large, he, hp, hq, hh, hlev, agree, hpar, htests, hnd]
  exact Voronoi.exponent_le_of_twistAgreement_not_dvd _ y _ z (succ k)
    large he hp hq hh hlev agree hpar htests hnd

/-- Amplified `charge` valuation lower bound for a `CyclicNormCharacter` satisfying
`twistAgreement` against `y` with base-level parity and `p ∤ |y(1)|`. -/
theorem CyclicNormCharacter.charge_val_lower_of_twistAgreement_not_dvd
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
    le (pw (N + t_hor + num 3) (num 20) * succ k) (val p (charge N t_hor)) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  ipra_derive [large, he, het, hp, hq, hh, hlev, agree, hpar, htests, hnd]
  exact Voronoi.charge_val_lower_of_twistAgreement_not_dvd _ y _ z (succ k)
    large he het hp hq hh hlev agree hpar htests hnd

/-- Constructive above-threshold forcing for a `CyclicNormCharacter`: whenever
`termValBound N e < k + 1`, `twistAgreement` and base-level parity force `p ∣ |y(1)|`. -/
theorem CyclicNormCharacter.dvd_y_one_of_twistAgreement_above_bound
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
    (habove : lt (termValBound N e) (succ k) ∈ theory D x) :
    dvd p (zabs (y.val one z)) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  ipra_derive [large, he, hp, hq, hh, hlev, agree, hpar, htests, habove]
  exact Voronoi.dvd_y_one_of_twistAgreement_above_bound _ y _ z (succ k)
    large he hp hq hh hlev agree hpar htests habove

/-- Constructive above-threshold forcing for an odd-exponent constant power-twist congruence:
whenever `termValBound N (2j+1) < k + 1`, `p` is forced to divide `|c|`. -/
theorem CyclicNormCharacter.dvd_const_of_odd_power_congr_above_bound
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
    (habove : lt (termValBound N (two * j + one)) (succ k) ∈ theory D x) :
    dvd p (zabs c) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  ipra_derive [large, hp, hq, hh, hlev, hcongr, htests, habove]
  exact Voronoi.dvd_const_of_odd_power_congr_above_bound _ _ (succ k) j c
    large hp hq hh hlev hcongr htests habove

-- ============================================================================
-- Section 3: Auxiliary-prime-free `SplitFamily` specializations
-- ============================================================================

private theorem oddPrimePower_dvd_level'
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

private theorem dyadicPower_dvd_level'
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

/-- Auxiliary-prime-free valuation ceiling from `twistAgreement` for any odd prime `p ∣ N`. -/
theorem SplitFamily.oddPrimePower_exponent_le_of_twistAgreement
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
    le (succ k) (termValBound N e) ∈ theory D x := by
  have hM2 : le two (N * pw p (succ k)) ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hr1 : le one (primePowerModulus p (succ k)) ∈ theory D x :=
    ipra_fact [hp] => primePowerModulus_one_le hp
  have hom := SplitFamily.primePowerCharTag_cyclicNormCharacter family hM2 hp
    (oddPrimePower_dvd_level' hp hne hpN)
  exact hom.exponent_le_of_twistAgreement_not_dvd y z cN large he hp family hr1 agree hpar hnd

/-- Auxiliary-prime-free above-threshold forcing of `p ∣ |y(1)|` for any odd prime `p ∣ N`. -/
theorem SplitFamily.oddPrimePower_dvd_y_one_above_bound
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
    (habove : lt (termValBound N e) (succ k) ∈ theory D x) :
    dvd p (zabs (y.val one z)) ∈ theory D x := by
  have hM2 : le two (N * pw p (succ k)) ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hr1 : le one (primePowerModulus p (succ k)) ∈ theory D x :=
    ipra_fact [hp] => primePowerModulus_one_le hp
  have hom := SplitFamily.primePowerCharTag_cyclicNormCharacter family hM2 hp
    (oddPrimePower_dvd_level' hp hne hpN)
  exact hom.dvd_y_one_of_twistAgreement_above_bound y z cN large he hp family hr1 agree hpar habove

/-- Auxiliary-prime-free valuation ceiling from `twistAgreement` when `4 ∣ N`. -/
theorem SplitFamily.dyadicPower_exponent_le_of_twistAgreement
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
    le (succ k) (termValBound N e) ∈ theory D x := by
  have hp2 : prime two ∈ theory D x := of_derivation .nil PhiLower.prime_two
  have hM2 : le two (N * pw two (succ k)) ∈ theory D x := (cN.mul_power (succ k) hp2).two_le
  have hr1 : le one (primePowerModulus two (succ k)) ∈ theory D x :=
    ipra_fact [hp2] => primePowerModulus_one_le hp2
  have hom := SplitFamily.primePowerCharTag_cyclicNormCharacter family hM2 hp2
    (dyadicPower_dvd_level' hp2 h4N)
  exact hom.exponent_le_of_twistAgreement_not_dvd y z cN large he hp2 family hr1 agree hpar hnd

/-- Auxiliary-prime-free above-threshold forcing of `2 ∣ |y(1)|` when `4 ∣ N`. -/
theorem SplitFamily.dyadicPower_dvd_y_one_above_bound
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
    (habove : lt (termValBound N e) (succ k) ∈ theory D x) :
    dvd two (zabs (y.val one z)) ∈ theory D x := by
  have hp2 : prime two ∈ theory D x := of_derivation .nil PhiLower.prime_two
  have hM2 : le two (N * pw two (succ k)) ∈ theory D x := (cN.mul_power (succ k) hp2).two_le
  have hr1 : le one (primePowerModulus two (succ k)) ∈ theory D x :=
    ipra_fact [hp2] => primePowerModulus_one_le hp2
  have hom := SplitFamily.primePowerCharTag_cyclicNormCharacter family hM2 hp2
    (dyadicPower_dvd_level' hp2 h4N)
  exact hom.dvd_y_one_of_twistAgreement_above_bound y z cN large he hp2 family hr1 agree hpar habove

#print axioms primePowerCharTag_quotient_eq
#print axioms characterValues_primePower_tower_read
#print axioms SplitFamily.coefficients_primePower_tower_rem
#print axioms CyclicNormCharacter.exponent_le_of_twistAgreement_not_dvd
#print axioms CyclicNormCharacter.charge_val_lower_of_twistAgreement_not_dvd
#print axioms CyclicNormCharacter.dvd_y_one_of_twistAgreement_above_bound
#print axioms CyclicNormCharacter.dvd_const_of_odd_power_congr_above_bound
#print axioms SplitFamily.oddPrimePower_exponent_le_of_twistAgreement
#print axioms SplitFamily.oddPrimePower_dvd_y_one_above_bound
#print axioms SplitFamily.dyadicPower_exponent_le_of_twistAgreement
#print axioms SplitFamily.dyadicPower_dvd_y_one_above_bound

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
