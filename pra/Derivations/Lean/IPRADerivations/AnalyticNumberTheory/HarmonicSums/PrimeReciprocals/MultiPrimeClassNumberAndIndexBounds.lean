import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.WeightedValuationSums
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiMultiPrimeProductBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassNumberLagrangeAndTowerCollapse

/-! # Multi-prime class-number divisibility, weighted index bounds, and Voronoi coupling

Connects `WeightedValuationSums.lean`, `VoronoiMultiPrimeProductBounds.lean`, and
`ClassNumberLagrangeAndTowerCollapse.lean` to prove:
1. Universal `PRAModel` lifting of pointwise prime-power divisibilities via
   `TermHull.bounded_test_iff` (no `Generated` hypothesis required):
   - `primewiseDvd_of_model`, `product_dvd_of_model_primewise`,
     `weightedValSum_lower_of_model_primewise`.
2. Prime-power and concrete `primePowerChar`-free non-Wieferich (`u^(p-1) ≢ 1 (mod p^2)`)
   and dyadic mod-`8` (`u ≡ 3, 5 (mod 8)`) class-number divisibility theorems:
   - `CyclicNormCharacter.{primePower_dvd_enlarged_classNumber_of_fullIdeal,
     primePower_le_val_enlarged_classNumber_of_fullIdeal}`
   - `integralCycle_{odd_nonWieferich,dyadic_rem_eight}_dvd_classNumber`
   - `Conductor.cyclotomicOrder_{odd_nonWieferich,dyadic_rem_eight}_dvd_classNumber`
   - `SplitFamily.{odd_nonWieferich,dyadic_rem_eight}_dvd_classNumber_and_indexOrder`
3. Multi-prime product, weighted valuation comparison, and stabilization on
   `OrderProgram.enlarged.classNumber`, `TraceOrder.indexOrder`, and `Voronoi.charge`:
   - `OrderProgram.{product_dvd_enlarged_classNumber_of_model,
     weightedValSum_enlarged_classNumber_stabilizes}`
   - `TraceOrder.{weightedValSum_enlarged_classNumber_le_indexOrder,
     weightedValSum_indexOrder_stabilizes}`
   - `Voronoi_exponentSum_and_amplified_charge_of_model`

Placed strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.RationalCyclicAction (integralCycle)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData RowGenerator)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialSupport (below below_of_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R reconstruct_of_below subst_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (coprime_pow_of_prime_not_dvd dyadic_primePowerChar_not_dvd_of_rem_eight
   odd_primePowerChar_not_dvd_of_fermat_ne_one primePowerChar
   primePowerModulus primePowerModulus_eq_pow_odd primePowerModulus_of_eq_two)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerProduct (product)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation
  (exponent_le_of_dvd isP prime_of_isP val)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
  (SplitFamily amplified_weightedExponentSum_le_charge_of_primewiseDvd_term
   exponentSum_le_termValBound_of_primewiseDvd_term product_dvd_term_of_primewiseDvd)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedValuationSums
  (exponentSum primewiseDvd primewiseDvd_iff_qfPrimewiseDvd qfPrimewiseDvd
   weightedExponentSum weightedValSum product_dvd_of_primewiseDvd
   two_pow_exponentSum_le_product product_le_of_primewiseDvd
   weightedValSum_lower_of_primewiseDvd weightedValSum_mono_of_dvd
   weightedValSum_stabilizes_of_below)
open LeanProofs.IPRA.Foundations.GeneratedModels
  (mem_and_iff mem_neg_iff of_derivation theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (BoundedTest bounded_test_iff)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {D : PRAModel} {pt : D.V}
variable {p s v r R0 K L N M M' c e t_hor a I U z u : PTm 1}
variable {f w F : PTm 2} {P : OrderProgram}
variable {A : TraceOrder 1} {G : RowGenerator 1}

-- ============================================================================
-- Section 1: Universal PRAModel lifting of pointwise prime-power divisibility
-- ============================================================================

/-- Lift pointwise prime-power divisibilities at all primes `p < M` into the object
formula `primewiseDvd f M z K` in any `PRAModel` (no `Generated` hypothesis required). -/
theorem primewiseDvd_of_model (D : PRAModel) (pt : D.V)
    (f : PTm 2) (M z K : PTm 1)
    (hpt : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f p z)) K ∈ theory D pt) :
    primewiseDvd f M z K ∈ theory D pt := by
  let φ : Fm PTm 2 :=
    (isP (var 0) ≐ one) ⟶ dvd (pw (var 0) (inst2 f (var 0) (Syn.shift z))) (Syn.shift K)
  have hqf : qfPrimewiseDvd f M z K ∈ theory D pt := by
    change Fm.all (lt (var 0) (Syn.shift M) ⟶ φ) ∈ theory D pt
    refine (bounded_test_iff D pt φ (BoundedTest.qf (φ := φ) ⟨trivial, trivial⟩) M).mpr ?_
    intro p hpM
    change ((isP (var 0) ≐ one) ⟶
      dvd (pw (var 0) (inst2 f (var 0) (Syn.shift z))) (Syn.shift K)).subst (Syn.inst p) ∈ theory D pt
    have hsimp :
        ((isP (var 0) ≐ one) ⟶
          dvd (pw (var 0) (inst2 f (var 0) (Syn.shift z))) (Syn.shift K)).subst (Syn.inst p) =
        ((isP p ≐ one) ⟶ dvd (pw p (inst2 f p z)) K) := by
      simp only [Fm.subst_imp, Fm.subst_eq, subst_isP, pw, subst_ap2,
        subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    rw [hsimp]
    by_cases hisp : (isP p ≐ one) ∈ theory D pt
    · have hp : prime p ∈ theory D pt := ipra_fact [hisp] => prime_of_isP hisp
      have hdv := hpt p hpM hp
      exact ipra_fact [hdv] => .impI hdv.wk
    · have hneg := mem_neg_iff.mpr hisp
      exact ipra_fact [hneg] => .impI (.botE _ (hneg.wk.impE .hyp0))
  exact ipra_fact [hqf] => (primewiseDvd_iff_qfPrimewiseDvd f M z K).mpr hqf

/-- Pointwise prime-power divisibility lifts to `product f z M ∣ K` and `2^(exponentSum f M z) ≤ K`. -/
theorem product_dvd_of_model_primewise
    (hK : le one K ∈ theory D pt)
    (hpt : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f p z)) K ∈ theory D pt) :
    dvd (product f z M) K ∈ theory D pt ∧
      le (pw two (exponentSum f M z)) K ∈ theory D pt := by
  have hd := primewiseDvd_of_model D pt f M z K hpt
  exact ⟨ipra_fact [hK, hd] => product_dvd_of_primewiseDvd hK hd,
    ipra_fact [hK, hd] => le_trans (two_pow_exponentSum_le_product f M z)
      (product_le_of_primewiseDvd hK hd)⟩

/-- Pointwise prime-power divisibility yields a weighted prime-valuation lower bound on `K`. -/
theorem weightedValSum_lower_of_model_primewise
    (hK : le one K ∈ theory D pt)
    (hpt : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f p z)) K ∈ theory D pt) :
    le (weightedExponentSum f w M z u) (weightedValSum w M K u) ∈ theory D pt := by
  have hd := primewiseDvd_of_model D pt f M z K hpt
  exact ipra_fact [hK, hd] => weightedValSum_lower_of_primewiseDvd f w hK hd

-- ============================================================================
-- Section 2: Prime-power, non-Wieferich, and mod-8 class-number divisibility
-- ============================================================================

/-- Direct prime-power class-number divisibility `p^s ∣ P.enlarged.classNumber` from a
`CyclicNormCharacter` of modulus `p^s` and a coprime full ideal with `p`-unit value. -/
theorem CyclicNormCharacter.primePower_dvd_enlarged_classNumber_of_fullIdeal
    (hom : CyclicNormCharacter D pt P.enlarged.E P.enlarged.d r (pw p s) F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hp : prime p ∈ theory D pt)
    (hr1 : le one r ∈ theory D pt)
    (hI : fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D pt)
    (hcop_r : (gcd r (weight I P.enlarged.d) ≐ one) ∈ theory D pt)
    (hnd : neg (dvd p (inst2 F (weight I P.enlarged.d) (var 0))) ∈ theory D pt) :
    dvd (pw p s) P.enlarged.classNumber ∈ theory D pt := by
  have pres := OrderProgram.enlarged_multiple (p := P) ord hr1
  have hr_dvd : dvd r (canonicalCharacterModulus P r) ∈ theory D pt :=
    of_derivation .nil (dvd_of_multiple (.eqRefl _))
  have hcop_R : (gcd (pw p s) (inst2 F (weight I P.enlarged.d) (var 0)) ≐ one) ∈ theory D pt :=
    ipra_fact [hp, hnd] => coprime_pow_of_prime_not_dvd hp hnd
  exact hom.dvd_enlarged_classNumber_of_coprime_fullIdeal ord pres hr_dvd hI hcop_r hcop_R

/-- Direct valuation lower bound `s ≤ v_p(P.enlarged.classNumber)` from a `CyclicNormCharacter`
of modulus `p^s` and a coprime full ideal with `p`-unit value. -/
theorem CyclicNormCharacter.primePower_le_val_enlarged_classNumber_of_fullIdeal
    (hom : CyclicNormCharacter D pt P.enlarged.E P.enlarged.d r (pw p s) F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hp : prime p ∈ theory D pt)
    (hr1 : le one r ∈ theory D pt)
    (hI : fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D pt)
    (hcop_r : (gcd r (weight I P.enlarged.d) ≐ one) ∈ theory D pt)
    (hnd : neg (dvd p (inst2 F (weight I P.enlarged.d) (var 0))) ∈ theory D pt) :
    le s (val p P.enlarged.classNumber) ∈ theory D pt := by
  have hdvd := hom.primePower_dvd_enlarged_classNumber_of_fullIdeal ord hp hr1 hI hcop_r hnd
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  exact ipra_fact [hp, hH1, hdvd] =>
    exponent_le_of_dvd hp.andE₁ (Common.pos_of_one_le hH1) hdvd

private theorem ne_zero_of_not_dvd {Γ : List (Fm PTm 1)} {p x : PTm 1}
    (hnd : Γ ⊢[PRAAx] neg (dvd p x)) : Γ ⊢[PRAAx] neg (x ≐ zero) :=
  .impI (hnd.wk.impE ((congrAp2 remF .hyp0 (.eqRefl p)).eqTrans (rem_zero p)))

private theorem odd_modulus_eq_pow {Γ : List (Fm PTm 1)} {p v : PTm 1}
    (hne : Γ ⊢[PRAAx] neg (p ≐ two)) :
    Γ ⊢[PRAAx] primePowerModulus p (v + one) ≐ pw p (v + two) := by
  have h1 := primePowerModulus_eq_pow_odd (s := v + one) hne
  have h2 : Γ ⊢[PRAAx] succ (v + one) ≐ v + two :=
    (add_succ v one).eqSymm
  exact h1.eqTrans (congrAp2 powF h2 (.eqRefl p))

private theorem dyadic_modulus_eq_pow {Γ : List (Fm PTm 1)} {v : PTm 1} :
    Γ ⊢[PRAAx] primePowerModulus two (v + one) ≐ pw two (v + num 3) := by
  have h1 := primePowerModulus_of_eq_two (Γ := Γ) (p := two) (s := v + one) (.eqRefl two)
  have h2 : Γ ⊢[PRAAx] (two * two) * pw two (v + one) ≐ pw two (succ (succ (v + one))) :=
    (by ipra_ring : Γ ⊢[PRAAx] (two * two) * pw two (v + one) ≐
      (pw two (v + one) * two) * two).eqTrans
      ((congrMul (pw_succ two (v + one)).eqSymm (.eqRefl two)).eqTrans
        (pw_succ two (succ (v + one))).eqSymm)
  have h3 : Γ ⊢[PRAAx] succ (succ (v + one)) ≐ v + num 3 := by
    refine (congrSucc (add_succ v one).eqSymm).eqTrans ?_
    exact (add_succ v two).eqSymm
  exact h1.eqTrans (h2.eqTrans (congrAp2 powF h3 (.eqRefl two)))

private theorem coprime_two_of_rem_eight {Γ : List (Fm PTm 1)} {u : PTm 1}
    (h8 : Γ ⊢[PRAAx] (rem u (num 8) ≐ num 3) ⋎ (rem u (num 8) ≐ num 5)) :
    Γ ⊢[PRAAx] gcd two u ≐ one := by
  have hp2 : Γ ⊢[PRAAx] prime two := PhiLower.prime_two
  have h2d8 : Γ ⊢[PRAAx] dvd two (num 8) := dvd_of_multiple (k := num 4) (by ipra_ring)
  have hrem2 : Γ ⊢[PRAAx] rem u two ≐ one := by
    refine .orE h8 ?_ ?_
    · let Δ := (rem u (num 8) ≐ num 3) :: Γ
      have h3r : Δ ⊢[PRAAx] rem (num 3) two ≐ one :=
        (rem_of_eq (by ipra_ring : Δ ⊢[PRAAx] (num 3 : PTm 1) ≐ one + two * one)).eqTrans
          ((Division.rem_add_mul one two one).eqTrans (Euler.rem_small (le_refl two) (le_refl two)))
      exact (rem_rem_of_dvd h2d8.wk).eqSymm.eqTrans ((rem_of_eq .hyp0).eqTrans h3r)
    · let Δ := (rem u (num 8) ≐ num 5) :: Γ
      have h5r : Δ ⊢[PRAAx] rem (num 5) two ≐ one :=
        (rem_of_eq (by ipra_ring : Δ ⊢[PRAAx] (num 5 : PTm 1) ≐ one + two * two)).eqTrans
          ((Division.rem_add_mul one two two).eqTrans (Euler.rem_small (le_refl two) (le_refl two)))
      exact (rem_rem_of_dvd h2d8.wk).eqSymm.eqTrans ((rem_of_eq .hyp0).eqTrans h5r)
  have hnd2 : Γ ⊢[PRAAx] neg (dvd two u) :=
    .impI (succ_ne_zero (a := zero) (hrem2.wk.eqSymm.eqTrans .hyp0))
  exact gcd_prime hp2 hnd2

/-- Concrete non-Wieferich class-number divisibility for odd primes:
if `p^(v+2) ∣ K` and a `p`-coprime full ideal `I` of `P.enlarged` satisfies
`weight(I)^(p-1) ≢ 1 (mod p^2)`, then `v < v_p(h_P)` and `p^(v+1) ∣ h_P`. -/
theorem integralCycle_odd_nonWieferich_dvd_classNumber
    (ordP : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hK : le one K ∈ theory D pt)
    (hcyc : integralCycle P.E P.e U P.d K ∈ theory D pt)
    (hp : prime p ∈ theory D pt) (hne : neg (p ≐ two) ∈ theory D pt)
    (hdvd : dvd (pw p (v + two)) K ∈ theory D pt)
    (hI : fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D pt)
    (hcop : (gcd p (weight I P.enlarged.d) ≐ one) ∈ theory D pt)
    (hferm : neg (rem (pw (weight I P.enlarged.d) (pred p)) (p * p) ≐ one) ∈ theory D pt) :
    lt v (val p P.enlarged.classNumber) ∈ theory D pt ∧
      dvd (pw p (succ v)) P.enlarged.classNumber ∈ theory D pt := by
  have hdvd_mod : dvd (primePowerModulus p (v + one)) K ∈ theory D pt :=
    ipra_fact [hne, hdvd] => dvd_congr_left (odd_modulus_eq_pow hne).eqSymm hdvd
  have hne_char : neg (primePowerChar p one (weight I P.enlarged.d) ≐ zero) ∈ theory D pt :=
    ipra_fact [hp, hne, hcop, hferm] =>
      ne_zero_of_not_dvd (odd_primePowerChar_not_dvd_of_fermat_ne_one hp hne (le_refl one) hcop hferm)
  exact integralCycle_lt_val_classNumber_of_fullIdeal_char_ne_zero
    ordP hK hcyc hp hdvd_mod hI hcop hne_char

/-- Concrete dyadic mod-`8` class-number divisibility:
if `2^(v+3) ∣ K` and a full ideal `I` of `P.enlarged` satisfies `weight(I) ≡ 3` or `5 (mod 8)`,
then `v < v_2(h_P)` and `2^(v+1) ∣ h_P`. -/
theorem integralCycle_dyadic_rem_eight_dvd_classNumber
    (ordP : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hK : le one K ∈ theory D pt)
    (hcyc : integralCycle P.E P.e U P.d K ∈ theory D pt)
    (hdvd : dvd (pw two (v + num 3)) K ∈ theory D pt)
    (hI : fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D pt)
    (h8 : ((rem (weight I P.enlarged.d) (num 8) ≐ num 3) ⋎
           (rem (weight I P.enlarged.d) (num 8) ≐ num 5)) ∈ theory D pt) :
    lt v (val two P.enlarged.classNumber) ∈ theory D pt ∧
      dvd (pw two (succ v)) P.enlarged.classNumber ∈ theory D pt := by
  have hp2 : prime two ∈ theory D pt := of_derivation .nil PhiLower.prime_two
  have hdvd_mod : dvd (primePowerModulus two (v + one)) K ∈ theory D pt :=
    ipra_fact [hdvd] => dvd_congr_left (dyadic_modulus_eq_pow (v := v)).eqSymm hdvd
  have hcop : (gcd two (weight I P.enlarged.d) ≐ one) ∈ theory D pt :=
    ipra_fact [h8] => coprime_two_of_rem_eight h8
  have hne_char : neg (primePowerChar two one (weight I P.enlarged.d) ≐ zero) ∈ theory D pt :=
    ipra_fact [h8] =>
      ne_zero_of_not_dvd (dyadic_primePowerChar_not_dvd_of_rem_eight (le_refl one) h8)
  exact integralCycle_lt_val_classNumber_of_fullIdeal_char_ne_zero
    ordP hK hcyc hp2 hdvd_mod hI hcop hne_char

/-- Odd-prime non-Wieferich class-number divisibility on `(cyclotomicOrder L).enlarged`. -/
theorem Conductor.cyclotomicOrder_odd_nonWieferich_dvd_classNumber
    (cL : Conductor D pt L)
    (hp : prime p ∈ theory D pt) (hne : neg (p ≐ two) ∈ theory D pt)
    (hdvd : dvd (pw p (v + two)) L ∈ theory D pt)
    (hI : fullIdeal (cyclotomicOrder L).enlarged.E I (cyclotomicOrder L).enlarged.d ∈ theory D pt)
    (hcop : (gcd p (weight I (cyclotomicOrder L).enlarged.d) ≐ one) ∈ theory D pt)
    (hferm : neg (rem (pw (weight I (cyclotomicOrder L).enlarged.d) (pred p)) (p * p) ≐ one)
      ∈ theory D pt) :
    lt v (val p (cyclotomicOrder L).enlarged.classNumber) ∈ theory D pt ∧
      dvd (pw p (succ v)) (cyclotomicOrder L).enlarged.classNumber ∈ theory D pt := by
  have hL1 : le one L ∈ theory D pt := ipra_fact [h2 := cL.two_le] => le_trans Common.one_le_two h2
  have cyc := cL.primitive_cycle (of_derivation .nil (dvd_refl L))
  exact integralCycle_odd_nonWieferich_dvd_classNumber
    cL.cyclotomic_order hL1 cyc hp hne hdvd hI hcop hferm

/-- Dyadic mod-`8` class-number divisibility on `(cyclotomicOrder L).enlarged`. -/
theorem Conductor.cyclotomicOrder_dyadic_rem_eight_dvd_classNumber
    (cL : Conductor D pt L)
    (hdvd : dvd (pw two (v + num 3)) L ∈ theory D pt)
    (hI : fullIdeal (cyclotomicOrder L).enlarged.E I (cyclotomicOrder L).enlarged.d ∈ theory D pt)
    (h8 : ((rem (weight I (cyclotomicOrder L).enlarged.d) (num 8) ≐ num 3) ⋎
           (rem (weight I (cyclotomicOrder L).enlarged.d) (num 8) ≐ num 5)) ∈ theory D pt) :
    lt v (val two (cyclotomicOrder L).enlarged.classNumber) ∈ theory D pt ∧
      dvd (pw two (succ v)) (cyclotomicOrder L).enlarged.classNumber ∈ theory D pt := by
  have hL1 : le one L ∈ theory D pt := ipra_fact [h2 := cL.two_le] => le_trans Common.one_le_two h2
  have cyc := cL.primitive_cycle (of_derivation .nil (dvd_refl L))
  exact integralCycle_dyadic_rem_eight_dvd_classNumber
    cL.cyclotomic_order hL1 cyc hdvd hI h8

/-- Odd-prime non-Wieferich divisibility into both `enlarged.classNumber` and `A.indexOrder one`. -/
theorem SplitFamily.odd_nonWieferich_dvd_classNumber_and_indexOrder
    (family : SplitFamily D pt N A G) (hN : le two N ∈ theory D pt)
    (hp : prime p ∈ theory D pt) (hne : neg (p ≐ two) ∈ theory D pt)
    (hdvd : dvd (pw p (v + two)) N ∈ theory D pt)
    (hI : let P := traceToOrderProgram A one
          fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D pt)
    (hcop : let P := traceToOrderProgram A one
            (gcd p (weight I P.enlarged.d) ≐ one) ∈ theory D pt)
    (hferm : let P := traceToOrderProgram A one
             neg (rem (pw (weight I P.enlarged.d) (pred p)) (p * p) ≐ one) ∈ theory D pt) :
    let P := traceToOrderProgram A one
    lt v (val p P.enlarged.classNumber) ∈ theory D pt ∧
      dvd (pw p (succ v)) P.enlarged.classNumber ∈ theory D pt ∧
      dvd (pw p (succ v)) (A.indexOrder one) ∈ theory D pt := by
  intro P
  have hN1 : le one N ∈ theory D pt := ipra_fact [hN] => le_trans Common.one_le_two hN
  obtain ⟨hlt, hdp⟩ := integralCycle_odd_nonWieferich_dvd_classNumber
    (traceToOrderProgram_mem_orderData family.index) hN1 (SplitFamily.integralCycle family hN)
    hp hne hdvd hI hcop hferm
  have hdi : dvd P.enlarged.classNumber (A.indexOrder one) ∈ theory D pt :=
    TraceOrder.enlarged_classNumber_dvd family.index
  exact ⟨hlt, hdp, ipra_fact [hdp, hdi] => dvd_trans_all hdp hdi⟩

/-- Dyadic mod-`8` divisibility into both `enlarged.classNumber` and `A.indexOrder one`. -/
theorem SplitFamily.dyadic_rem_eight_dvd_classNumber_and_indexOrder
    (family : SplitFamily D pt N A G) (hN : le two N ∈ theory D pt)
    (hdvd : dvd (pw two (v + num 3)) N ∈ theory D pt)
    (hI : let P := traceToOrderProgram A one
          fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D pt)
    (h8 : let P := traceToOrderProgram A one
          ((rem (weight I P.enlarged.d) (num 8) ≐ num 3) ⋎
           (rem (weight I P.enlarged.d) (num 8) ≐ num 5)) ∈ theory D pt) :
    let P := traceToOrderProgram A one
    lt v (val two P.enlarged.classNumber) ∈ theory D pt ∧
      dvd (pw two (succ v)) P.enlarged.classNumber ∈ theory D pt ∧
      dvd (pw two (succ v)) (A.indexOrder one) ∈ theory D pt := by
  intro P
  have hN1 : le one N ∈ theory D pt := ipra_fact [hN] => le_trans Common.one_le_two hN
  obtain ⟨hlt, hdp⟩ := integralCycle_dyadic_rem_eight_dvd_classNumber
    (traceToOrderProgram_mem_orderData family.index) hN1 (SplitFamily.integralCycle family hN)
    hdvd hI h8
  have hdi : dvd P.enlarged.classNumber (A.indexOrder one) ∈ theory D pt :=
    TraceOrder.enlarged_classNumber_dvd family.index
  exact ⟨hlt, hdp, ipra_fact [hdp, hdi] => dvd_trans_all hdp hdi⟩

-- ============================================================================
-- Section 3: Multi-prime products, weighted sums, and stabilization
-- ============================================================================

/-- Lift pointwise prime-power divisibilities into product divisibility, binary-exponent sum
bounds, and weighted valuation lower bounds on `P.enlarged.classNumber`. -/
theorem OrderProgram.product_dvd_enlarged_classNumber_of_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hpt : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f p z)) P.enlarged.classNumber ∈ theory D pt) :
    dvd (product f z M) P.enlarged.classNumber ∈ theory D pt ∧
      le (pw two (exponentSum f M z)) P.enlarged.classNumber ∈ theory D pt ∧
      le (weightedExponentSum f w M z u) (weightedValSum w M P.enlarged.classNumber u)
        ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  obtain ⟨hd, hpow⟩ := product_dvd_of_model_primewise (f := f) (M := M) (z := z) hH1 hpt
  have hw := weightedValSum_lower_of_model_primewise (f := f) (w := w) (M := M) (z := z) (u := u)
    hH1 hpt
  exact ⟨hd, hpow, hw⟩

/-- Exact `FactorVector.R` reconstruction and `weightedValSum` stabilization for
`P.enlarged.classNumber` above any strict upper bound `M`. -/
theorem OrderProgram.weightedValSum_enlarged_classNumber_stabilizes
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hlt : lt P.enlarged.classNumber M ∈ theory D pt)
    (hle : le M M' ∈ theory D pt) :
    (R M P.enlarged.classNumber ≐ P.enlarged.classNumber) ∈ theory D pt ∧
      (weightedValSum w M' P.enlarged.classNumber u ≐
       weightedValSum w M P.enlarged.classNumber u) ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  have hbel : below P.enlarged.classNumber M ∈ theory D pt :=
    ipra_fact [hH1, hlt] => below_of_lt hH1 hlt
  exact ⟨ipra_fact [hH1, hbel] => reconstruct_of_below hH1 hbel,
    ipra_fact [hH1, hbel, hle] => weightedValSum_stabilizes_of_below w u hH1 hbel hle⟩

/-- Monotonicity of `weightedValSum` from `(traceToOrderProgram A c).enlarged.classNumber`
to `A.indexOrder c`. -/
theorem TraceOrder.weightedValSum_enlarged_classNumber_le_indexOrder
    (h : Supported (theory D pt) (fun Γ => IndexData Γ A c)) :
    le (weightedValSum w M (traceToOrderProgram A c).enlarged.classNumber u)
      (weightedValSum w M (A.indexOrder c) u) ∈ theory D pt := by
  have ord := traceToOrderProgram_mem_orderData h
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  have hdvd := TraceOrder.enlarged_classNumber_dvd h
  obtain ⟨_, uses, data⟩ := h.obtain_context
  have hI1 : le one (A.indexOrder c) ∈ theory D pt := of_derivation uses data.bounds.andE₁
  exact ipra_fact [hH1, hI1, hdvd] => weightedValSum_mono_of_dvd w M u hH1 hI1 hdvd

/-- Exact `FactorVector.R` reconstruction and `weightedValSum` stabilization for
`A.indexOrder c` above any strict upper bound `M`. -/
theorem TraceOrder.weightedValSum_indexOrder_stabilizes
    (h : Supported (theory D pt) (fun Γ => IndexData Γ A c))
    (hlt : lt (A.indexOrder c) M ∈ theory D pt)
    (hle : le M M' ∈ theory D pt) :
    (R M (A.indexOrder c) ≐ A.indexOrder c) ∈ theory D pt ∧
      (weightedValSum w M' (A.indexOrder c) u ≐
       weightedValSum w M (A.indexOrder c) u) ∈ theory D pt := by
  obtain ⟨_, uses, data⟩ := h.obtain_context
  have hI1 : le one (A.indexOrder c) ∈ theory D pt := of_derivation uses data.bounds.andE₁
  have hbel : below (A.indexOrder c) M ∈ theory D pt :=
    ipra_fact [hI1, hlt] => below_of_lt hI1 hlt
  exact ⟨ipra_fact [hI1, hbel] => reconstruct_of_below hI1 hbel,
    ipra_fact [hI1, hbel, hle] => weightedValSum_stabilizes_of_below w u hI1 hbel hle⟩

/-- Model-level Voronoi multi-prime product divisibility, global exponent-sum ceiling,
and `(N + t_hor + 3)^20`-amplified weighted valuation lower bound on `Voronoi.charge`. -/
theorem Voronoi_exponentSum_and_amplified_charge_of_model
    (hN : le (num 6) N ∈ theory D pt)
    (he : le one e ∈ theory D pt)
    (het : lt e t_hor ∈ theory D pt)
    (hpt : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f p z)) (NewtonUnitMatrix.term N e) ∈ theory D pt) :
    dvd (product f z M) (NewtonUnitMatrix.term N e) ∈ theory D pt ∧
      le (exponentSum f M z) (Voronoi.termValBound N e) ∈ theory D pt ∧
      le (pw (N + t_hor + num 3) (num 20) * weightedExponentSum f w M z u)
        (weightedValSum w M (NewtonUnitMatrix.charge N t_hor) u) ∈ theory D pt := by
  have hd := primewiseDvd_of_model D pt f M z (NewtonUnitMatrix.term N e) hpt
  exact ⟨ipra_fact [hN, he, hd] => product_dvd_term_of_primewiseDvd hN he hd,
    ipra_fact [hN, he, hd] => exponentSum_le_termValBound_of_primewiseDvd_term hN he (le_refl e) hd,
    ipra_fact [hN, he, het, hd] =>
      amplified_weightedExponentSum_le_charge_of_primewiseDvd_term f w hN he het hd⟩

#print axioms primewiseDvd_of_model
#print axioms product_dvd_of_model_primewise
#print axioms weightedValSum_lower_of_model_primewise
#print axioms CyclicNormCharacter.primePower_dvd_enlarged_classNumber_of_fullIdeal
#print axioms CyclicNormCharacter.primePower_le_val_enlarged_classNumber_of_fullIdeal
#print axioms integralCycle_odd_nonWieferich_dvd_classNumber
#print axioms integralCycle_dyadic_rem_eight_dvd_classNumber
#print axioms Conductor.cyclotomicOrder_odd_nonWieferich_dvd_classNumber
#print axioms Conductor.cyclotomicOrder_dyadic_rem_eight_dvd_classNumber
#print axioms SplitFamily.odd_nonWieferich_dvd_classNumber_and_indexOrder
#print axioms SplitFamily.dyadic_rem_eight_dvd_classNumber_and_indexOrder
#print axioms OrderProgram.product_dvd_enlarged_classNumber_of_model
#print axioms OrderProgram.weightedValSum_enlarged_classNumber_stabilizes
#print axioms TraceOrder.weightedValSum_enlarged_classNumber_le_indexOrder
#print axioms TraceOrder.weightedValSum_indexOrder_stabilizes
#print axioms Voronoi_exponentSum_and_amplified_charge_of_model

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
