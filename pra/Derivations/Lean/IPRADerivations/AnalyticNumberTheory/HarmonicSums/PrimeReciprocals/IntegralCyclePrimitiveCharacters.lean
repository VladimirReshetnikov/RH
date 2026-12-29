import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicNormCharacters
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.IntegralCyclePrincipalNormTag
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeFactorRows
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SpecializeTactic

/-! # Primitive-logarithm cyclic norm characters from integral cycles and split families

Combines the discrete-logarithm character `primitiveCharTag q R` (`PrimitiveLogAlgebra`)
with the unconditional principal norm law `integralCycle_enlarged_principal_norm_rem_eq_one`
(`IntegralCyclePrincipalNormTag`) to construct unconditional `CyclicNormCharacter`,
`OnClasses`, cardinality bound, represented quotient, `dvd_indexOrder`, and
`Voronoi.primeZeros` instances from:

1. Any `P : OrderProgram` carrying an `integralCycle P.E P.e U P.d K` with a prime
   `q ∣ K` and any divisor `R ∣ pred q` (`1 ≤ R`),
2. Any `Conductor D x L` with a prime `q ∣ L` and `R ∣ pred q` (`1 ≤ R`),
3. Any `SplitFamily D x M A G` (`2 ≤ M`), via the new theorem
   `SplitFamily.integralCycle : integralCycle A.E A.a G.T A.dim M ∈ theory D x`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant (isRatField isRatField_zero_or_nonzero_inRegAlg)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular (matAdd matAdd_zero_left zeroMat)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (freePowers integralCycle power subst_power)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect integral_of_integer)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLevelPrefix (nextRow)
open LeanProofs.IPRA.Analysis.RationalLocalInversion (scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat integralRect matEq matEq_refl matEq_symm matEq_trans subst_identityMat)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matAdd_sub_cancel matSub subst_matSub)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation
  (actsLeft actsLeft_congr actsLeft_power modAt nat_scale_add regular_power symmAt transAt)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (inRegAlg inRegAlg_id inRegAlg_sub isRatAlg)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primitiveCharTag primitiveCharTag_at primitiveChar_congr_rem primitiveChar_lt
   primitiveChar_mul_of_coprime primitiveChar_one primitiveSeed primitive_seed primitive_seed_unit)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
  (normalized normalized_at normalized_live splitRows split_at)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi (SplitFamily)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
  (Conductor canonicalSplitPrime canonicalSplitQuotient
   integralCycle_enlarged_principal_norm_rem_eq_one splitFamily_canonicalSplitAt)

variable {D : PRAModel} {x : D.V} {E d q R K L M U : PTm 1} {P : OrderProgram}
  {A : TraceOrder 1} {G : RowGenerator 1}

/-- Any order program whose principal norms coprime to a prime `q` are `≡ 1 (mod q)`
turns `primitiveCharTag q R` (`R ∣ pred q`) into a `CyclicNormCharacter`. -/
theorem primitiveCharTag_cyclicNormCharacter_of_principal_one
    (hq : prime q ∈ theory D x)
    (hR : le one R ∈ theory D x)
    (hdvd : dvd R (pred q) ∈ theory D x)
    (hprin : ∀ {u}, (gcd q u ≐ one) ∈ theory D x → ElementNorm D x E d u →
      (rem u q ≐ rem one q) ∈ theory D x) :
    CyclicNormCharacter D x E d q R (primitiveCharTag q R) where
  posR := hR
  oneF := by
    rw [primitiveCharTag_at]
    exact ipra_fact [hq] => primitiveChar_one hq
  reducedF := fun _ => by
    rw [primitiveCharTag_at]
    exact ipra_fact [hR] => primitiveChar_lt hR
  addF := fun hu hv => by
    rw [primitiveCharTag_at, primitiveCharTag_at, primitiveCharTag_at]
    exact ipra_fact [hq, hdvd, hu, hv] => primitiveChar_mul_of_coprime hq hdvd hu hv
  principalF := fun hu hn => by
    rw [primitiveCharTag_at]
    have hrem := hprin hu hn
    exact ipra_fact [hq, hrem] => (primitiveChar_congr_rem hrem).eqTrans (primitiveChar_one hq)

/-- Every `OrderProgram` carrying an `integralCycle` of period `K` yields an
unconditional `CyclicNormCharacter` on `P.enlarged` for any prime `q ∣ K` and `R ∣ pred q`. -/
theorem integralCycle_primitiveCharTag_cyclicNormCharacter
    (P : OrderProgram)
    (ordP : orderData P.E P.e P.d P.D ∈ theory D x)
    (hK : le one K ∈ theory D x)
    (hcyc : integralCycle P.E P.e U P.d K ∈ theory D x)
    (hq : prime q ∈ theory D x)
    (hqK : dvd q K ∈ theory D x)
    (hR : le one R ∈ theory D x)
    (hdvd : dvd R (pred q) ∈ theory D x) :
    CyclicNormCharacter D x P.enlarged.E P.enlarged.d q R (primitiveCharTag q R) := by
  have hq1 : le one q ∈ theory D x := ipra_fact [hq] => le_trans Common.one_le_two hq.andE₁
  exact primitiveCharTag_cyclicNormCharacter_of_principal_one hq hR hdvd fun hcop hn =>
    integralCycle_enlarged_principal_norm_rem_eq_one P ordP hK hq1 hqK hcyc hcop hn

/-- Concrete `OnClasses` instance from an `integralCycle` and `primitiveCharTag q R`. -/
theorem integralCycle_primitiveCharTag_onEnlargedValues
    (P : OrderProgram)
    (ordP : orderData P.E P.e P.d P.D ∈ theory D x)
    (hK : le one K ∈ theory D x)
    (hcyc : integralCycle P.E P.e U P.d K ∈ theory D x)
    (hq : prime q ∈ theory D x)
    (hqK : dvd q K ∈ theory D x)
    (hR : le one R ∈ theory D x)
    (hdvd : dvd R (pred q) ∈ theory D x) :
    OnClasses D x
      (characterValues P (canonicalCharacterModulus P q) (primitiveCharTag q R))
      (canonicalCharacterModulus P q)
      (characterReader P (canonicalCharacterModulus P q) (primitiveCharTag q R)) R := by
  have hq1 : le one q ∈ theory D x := ipra_fact [hq] => le_trans Common.one_le_two hq.andE₁
  exact (integralCycle_primitiveCharTag_cyclicNormCharacter P ordP hK hcyc hq hqK hR hdvd).onEnlargedValues_canonical
    ordP hq1

/-- Cardinality bound `card ≤ R` for the `integralCycle` primitive-logarithm character quotient. -/
theorem integralCycle_primitiveCharTag_card_le
    (P : OrderProgram)
    (ordP : orderData P.E P.e P.d P.D ∈ theory D x)
    (hK : le one K ∈ theory D x)
    (hcyc : integralCycle P.E P.e U P.d K ∈ theory D x)
    (hq : prime q ∈ theory D x)
    (hqK : dvd q K ∈ theory D x)
    (hR : le one R ∈ theory D x)
    (hdvd : dvd R (pred q) ∈ theory D x) :
    le (characterValues P (canonicalCharacterModulus P q) (primitiveCharTag q R)).card R
      ∈ theory D x := by
  have hq1 : le one q ∈ theory D x := ipra_fact [hq] => le_trans Common.one_le_two hq.andE₁
  exact (integralCycle_primitiveCharTag_cyclicNormCharacter P ordP hK hcyc hq hqK hR hdvd).card_le_canonical
    ordP hq1

/-- Unconditional `CyclicNormCharacter` on `(cyclotomicOrder L).enlarged` for any
prime `q ∣ L` and `R ∣ pred q`. -/
theorem Conductor.cyclotomicOrder_primitiveCharTag_cyclicNormCharacter
    (c : Conductor D x L)
    (hq : prime q ∈ theory D x)
    (hqL : dvd q L ∈ theory D x)
    (hR : le one R ∈ theory D x)
    (hdvd : dvd R (pred q) ∈ theory D x) :
    CyclicNormCharacter D x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d
      q R (primitiveCharTag q R) := by
  have hL : le one L ∈ theory D x := ipra_fact [h2 := c.two_le] => le_trans Common.one_le_two h2
  have ord_q := c.cyclotomic_order
  have cyc := c.primitive_cycle (of_derivation .nil (dvd_refl L))
  exact integralCycle_primitiveCharTag_cyclicNormCharacter (cyclotomicOrder L) ord_q hL cyc hq hqL hR hdvd

/-- Unconditional `OnClasses` instance on `(cyclotomicOrder L).enlarged` for any
prime `q ∣ L` and `R ∣ pred q`. -/
theorem Conductor.cyclotomicOrder_primitiveCharTag_onEnlargedValues
    (c : Conductor D x L)
    (hq : prime q ∈ theory D x)
    (hqL : dvd q L ∈ theory D x)
    (hR : le one R ∈ theory D x)
    (hdvd : dvd R (pred q) ∈ theory D x) :
    OnClasses D x
      (characterValues (cyclotomicOrder L) (canonicalCharacterModulus (cyclotomicOrder L) q)
        (primitiveCharTag q R))
      (canonicalCharacterModulus (cyclotomicOrder L) q)
      (characterReader (cyclotomicOrder L) (canonicalCharacterModulus (cyclotomicOrder L) q)
        (primitiveCharTag q R)) R := by
  have hL : le one L ∈ theory D x := ipra_fact [h2 := c.two_le] => le_trans Common.one_le_two h2
  have ord_q := c.cyclotomic_order
  have cyc := c.primitive_cycle (of_derivation .nil (dvd_refl L))
  exact integralCycle_primitiveCharTag_onEnlargedValues (cyclotomicOrder L) ord_q hL cyc hq hqL hR hdvd

private theorem rem_eq_one_of_actsLeft_id {n : ℕ} {Γ : List (Fm PTm n)} {q m L w : PTm n}
    (hq : Γ ⊢[PRAAx] prime q) (hw : Γ ⊢[PRAAx] le one w)
    (live : Γ ⊢[PRAAx] neg (Analysis.RationalLocalModuleLength.peDivRect q one L one m))
    (hact : Γ ⊢[PRAAx] actsLeft q one (identityMat m) L m one w) :
    Γ ⊢[PRAAx] rem w q ≐ one := by
  let d := pred w
  have hdw : Γ ⊢[PRAAx] d + one ≐ w :=
    (succ_eq_add_one d).eqSymm.eqTrans (Common.pos_of_one_le hw).eqSymm
  have hbal : Γ ⊢[PRAAx] matEq
      (matAdd (scaleMat (natCode d) L one m) (scaleMat (natCode one) L one m) one m)
      (matAdd (zeroMat one m) (scaleMat (natCode w) L one m) one m) one m :=
    matEq_trans (nat_scale_add d one L one m)
      (matEq_trans (Analysis.RationalMatrixValuation.nat_scale_congr L one m hdw)
        (matEq_symm (matAdd_zero_left _ one m)))
  have hcd : Γ ⊢[PRAAx] modAt q one (scaleMat (natCode w) L one m)
      (scaleMat (natCode one) L one m) one m :=
    transAt hq (symmAt hq hact) (Analysis.RationalMatrixValuation.actsLeft_id one L m one hq)
  have hmod0 : Γ ⊢[PRAAx] modAt q one (scaleMat (natCode d) L one m) (zeroMat one m) one m :=
    Analysis.RationalMatrixValuation.balanceAt hq hbal hcd
  have hdiv_dL : Γ ⊢[PRAAx] Analysis.RationalLocalModuleLength.peDivRect q one
      (scaleMat (natCode d) L one m) one m :=
    Analysis.RationalMatrixValuation.divisibleAt hq hmod0
      (Analysis.RationalLocalModuleLength.peDivRect_zeroMat q one one m hq)
  ipra_cases eq_or_ne (rem d q) zero as [off, on] with [hq, hdw, live, hdiv_dL]
  · have h1d : _ ⊢[PRAAx] w ≐ one + d := hdw.eqSymm.eqTrans (add_comm d one)
    exact (rem_of_eq h1d).eqTrans
      ((rem_add_of_dvd one off).eqTrans (Euler.rem_small hq.andE₁ hq.andE₁))
  · have nz : _ ⊢[PRAAx] neg (d ≐ zero) :=
      .impI (on.wk.impE ((rem_of_eq .hyp0).eqTrans (rem_zero q)))
    have unit := Analysis.RationalMatrixValuation.natural_unit hq
      (OrderTactics.one_le_of_ne_zero nz) on
    have hkill : _ ⊢[PRAAx] Analysis.RationalLocalModuleLength.peDivRect q one L one m :=
      Analysis.RationalMatrixValuation.divide_integral hq
        (Analysis.RationalMatrixValuation.unscale hq unit
          (Analysis.RationalMatrixValuation.bound_of_divisible hq hdiv_dL))
    exact .botE _ (live.impE hkill)

private theorem freePowers_of_splitAt {n : ℕ} {Γ : List (Fm PTm n)}
    {q h M E a T m H X : PTm n}
    (hAlg : Γ ⊢[PRAAx] isRatAlg E a m)
    (hfield : Γ ⊢[PRAAx] isRatField E a m)
    (hreg : Γ ⊢[PRAAx] inRegAlg E a m T)
    (hint : Γ ⊢[PRAAx] integerRect T m m)
    (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h)
    (hM : Γ ⊢[PRAAx] le two M)
    (hlev : Γ ⊢[PRAAx] pred q ≐ h * M)
    (hx : Γ ⊢[PRAAx] integralRect q X m one)
    (hrows : Γ ⊢[PRAAx] splitRows q h M T m H)
    (hnorm : Γ ⊢[PRAAx] normalized q M H X m) :
    Γ ⊢[PRAAx] freePowers T m M := by
  unfold freePowers
  ipra_enter [hj1, hjM] with [hAlg, hfield, hreg, hint, hq, hh, hM, hlev, hx, hrows, hnorm] using
    [Analysis.RationalPrimeValuation.subst_nonzero, subst_determinant, subst_matSub, subst_power,
     subst_identityMat,
     Analysis.RationalStarAlgebraTraceForm.subst_isRatAlg,
     Analysis.RationalBlockAlgebraDeterminant.subst_isRatField,
     Analysis.RationalStarAlgebraTraceForm.subst_inRegAlg,
     Analysis.RationalIntegralBlocks.subst_integerRect,
     AnalyticNumberTheory.Fermat.subst_prime,
     Analysis.RationalMatrixAlgebra.subst_integralRect,
     AnalyticNumberTheory.ModularArithmetic.Jacobi.subst_splitRows,
     AnalyticNumberTheory.ModularArithmetic.Jacobi.subst_normalized,
     PTm.subst_pred]
  ipra_scope j sh Δ
  let B := matSub (power (sh T) (sh m) j) (identityMat (sh m)) (sh m) (sh m)
  have hB_reg : Δ ⊢[PRAAx] inRegAlg (sh E) (sh a) (sh m) B :=
    inRegAlg_sub (regular_power j hAlg hreg) (inRegAlg_id (sh E) (sh a) (sh m) hAlg)
  refine .orE (isRatField_zero_or_nonzero_inRegAlg hfield hB_reg) ?_ Prf.hyp0
  have hTj : (matEq B (zeroMat (sh m) (sh m)) (sh m) (sh m) :: Δ) ⊢[PRAAx]
      matEq (power (sh T) (sh m) j) (identityMat (sh m)) (sh m) (sh m) :=
    matEq_trans (matEq_symm (matAdd_sub_cancel (power (sh T) (sh m) j) (identityMat (sh m)) (sh m) (sh m)))
      (matEq_trans (Analysis.RationalBlockTriangular.matAdd_congr_matEq Prf.hyp0 (matEq_refl _ _ _))
        (matAdd_zero_left (identityMat (sh m)) (sh m) (sh m)))
  have hunit1 : (matEq B (zeroMat (sh m) (sh m)) (sh m) (sh m) :: Δ) ⊢[PRAAx] gcd one (sh M) ≐ one :=
    Gcd.coprime_symm (coprime_one (sh M))
  have hrow1 := (split_at (u := one) hrows.wk hM.wk).andE₁.impE hunit1
  have hlive : (matEq B (zeroMat (sh m) (sh m)) (sh m) (sh m) :: Δ) ⊢[PRAAx]
      neg (Analysis.RationalLocalModuleLength.peDivRect (sh q) one (nextRow (sh H) one (sh m)) one (sh m)) :=
    (normalized_live hq hM hx hnorm).wk
  let g := primitiveSeed (sh q)
  have hact_pow := actsLeft_power j hq.wk (integral_of_integer hq.wk hint.wk) hrow1.andE₂
  have hpow_eq : (matEq B (zeroMat (sh m) (sh m)) (sh m) (sh m) :: Δ) ⊢[PRAAx]
      pw (pw g (sh h * one)) j ≐ pw g (sh h * j) :=
    (congrAp2 powF (.eqRefl j) (congrAp2 powF (Common.mul_one_right (sh h)) (.eqRefl g))).eqTrans
      (pw_pow g (sh h) j)
  have hact_id := actsLeft_congr hq.wk hTj hpow_eq hact_pow
  have hg1 : (matEq B (zeroMat (sh m) (sh m)) (sh m) (sh m) :: Δ) ⊢[PRAAx] le one g :=
    OrderTactics.one_le_of_ne_zero (.impI ((primitive_seed_unit (sh q) hq.wk).andE₂.wk.impE
      ((rem_of_eq Prf.hyp0).eqTrans (rem_zero (sh q)))))
  have hw1 := pw_one_le hg1 (sh h * j)
  have hrem1 := rem_eq_one_of_actsLeft_id hq.wk hw1 hlive hact_id
  have test : (matEq B (zeroMat (sh m) (sh m)) (sh m) (sh m) :: Δ) ⊢[PRAAx] _ :=
    (primitive_seed (sh q) hq).andE₂.wk
  ipra_specialize test at (sh h * j) as row using [pw, rem]
  have hsmall : (matEq B (zeroMat (sh m) (sh m)) (sh m) (sh m) :: Δ) ⊢[PRAAx]
      lt (sh h * j) (pred (pw (sh q) one)) :=
    lt_congr (.eqRefl _) (hlev.wk.eqSymm.eqTrans (congrPred (pw_one (sh q))).eqSymm)
      (Order.mul_lt_mul_left hh.wk hjM.wk)
  have hne : (matEq B (zeroMat (sh m) (sh m)) (sh m) (sh m) :: Δ) ⊢[PRAAx]
      neg (sh h * j ≐ zero) :=
    .impI (lt_irrefl zero _ (le_congr (.eqRefl one) Prf.hyp0
      (Common.one_le_mul (sh h) j hh.wk hj1.wk).wk))
  exact .botE _ (((row.impE hsmall).impE hne).impE hrem1)

/-- Every `SplitFamily D x M A G` (`2 ≤ M`) yields an `integralCycle` of exact
period `M` on `A` in `theory D x`. -/
theorem SplitFamily.integralCycle (family : SplitFamily D x M A G)
    (hM : le two M ∈ theory D x) :
    integralCycle A.E A.a G.T A.dim M ∈ theory D x := by
  obtain ⟨Γ₀, uses, data⟩ := family.index.obtain_context
  have hAlg : isRatAlg A.E A.a A.dim ∈ theory D x := of_derivation uses data.valid.andE₂.andE₁.andE₁.andE₁
  have hfield : isRatField A.E A.a A.dim ∈ theory D x := of_derivation uses data.field
  have s := splitFamily_canonicalSplitAt family hM
  have hfree := ipra_fact [hAlg, hfield, hr := s.regular, hi := s.integral,
    hq := s.prime, hh := s.pos, hM, hl := s.level, hx := s.column,
    hrows := s.rows, hnorm := s.norm] =>
    freePowers_of_splitAt hAlg hfield hr hi hq hh hM hl hx hrows hnorm
  exact ipra_fact [hr := s.regular, hi := s.integral, hp := s.period, hfree] =>
    .andI hr (.andI hi (.andI hp hfree))

/-- Unconditional `CyclicNormCharacter` on `(traceToOrderProgram A one).enlarged`
from any `SplitFamily D x M A G` (`2 ≤ M`), prime `r ∣ M`, and `R ∣ pred r`. -/
theorem SplitFamily.primitiveCharTag_cyclicNormCharacter
    (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    {r : PTm 1} (hr : prime r ∈ theory D x) (hrM : dvd r M ∈ theory D x)
    (hR : le one R ∈ theory D x) (hdvd : dvd R (pred r) ∈ theory D x) :
    let P := traceToOrderProgram A one
    CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R (primitiveCharTag r R) := by
  have hM1 : le one M ∈ theory D x := ipra_fact [hM] => le_trans Common.one_le_two hM
  exact integralCycle_primitiveCharTag_cyclicNormCharacter (traceToOrderProgram A one)
    (traceToOrderProgram_mem_orderData family.index) hM1 (SplitFamily.integralCycle family hM)
    hr hrM hR hdvd

/-- Unconditional `OnClasses` instance from any `SplitFamily D x M A G`, prime `r ∣ M`,
and `R ∣ pred r`. -/
theorem SplitFamily.primitiveCharTag_onEnlargedValues
    (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    {r : PTm 1} (hr : prime r ∈ theory D x) (hrM : dvd r M ∈ theory D x)
    (hR : le one R ∈ theory D x) (hdvd : dvd R (pred r) ∈ theory D x) :
    let P := traceToOrderProgram A one
    let l := canonicalCharacterModulus P r
    OnClasses D x (characterValues P l (primitiveCharTag r R)) l
      (characterReader P l (primitiveCharTag r R)) R := by
  have hM1 : le one M ∈ theory D x := ipra_fact [hM] => le_trans Common.one_le_two hM
  exact integralCycle_primitiveCharTag_onEnlargedValues (traceToOrderProgram A one)
    (traceToOrderProgram_mem_orderData family.index) hM1 (SplitFamily.integralCycle family hM)
    hr hrM hR hdvd

/-- Represented quotient on a `SplitFamily` from a prime `r ∣ M` and `R ∣ pred r`. -/
theorem SplitFamily.primitiveCharTag_representedQuotient
    (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    {r : PTm 1} (hr : prime r ∈ theory D x) (hrM : dvd r M ∈ theory D x)
    (hR : le one R ∈ theory D x) (hdvd : dvd R (pred r) ∈ theory D x) :
    let P := traceToOrderProgram A one
    A.representedQuotient one
      (characterValues P (canonicalCharacterModulus P r) (primitiveCharTag r R)).card D x := by
  have hr1 : le one r ∈ theory D x := ipra_fact [hr] => le_trans Common.one_le_two hr.andE₁
  exact (SplitFamily.primitiveCharTag_cyclicNormCharacter family hM hr hrM hR hdvd).representedQuotient
    family.index hr1

/-- The quotient cardinality divides `A.indexOrder one`. -/
theorem SplitFamily.primitiveCharTag_dvd_indexOrder
    (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    {r : PTm 1} (hr : prime r ∈ theory D x) (hrM : dvd r M ∈ theory D x)
    (hR : le one R ∈ theory D x) (hdvd : dvd R (pred r) ∈ theory D x) :
    let P := traceToOrderProgram A one
    dvd (characterValues P (canonicalCharacterModulus P r) (primitiveCharTag r R)).card
      (A.indexOrder one) ∈ theory D x := by
  have hr1 : le one r ∈ theory D x := ipra_fact [hr] => le_trans Common.one_le_two hr.andE₁
  exact (SplitFamily.primitiveCharTag_cyclicNormCharacter family hM hr hrM hR hdvd).dvd_indexOrder
    family.index hr1

/-- Unconditional `Voronoi.primeZeros` from a `SplitFamily D x M A G`, prime `r ∣ M`,
and prime power `pw p (succ k) ∣ pred r`. -/
theorem SplitFamily.primitiveCharTag_primeZeros
    (c₀ : PTm 1) (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    {p k r : PTm 1} (hp : prime p ∈ theory D x)
    (hr : prime r ∈ theory D x) (hrM : dvd r M ∈ theory D x)
    (hdvd : dvd (pw p (succ k)) (pred r) ∈ theory D x) :
    let P := traceToOrderProgram A one
    let l := canonicalCharacterModulus P r
    let b := characterValues P l (primitiveCharTag r (pw p (succ k)))
    let χ := characterReader P l (primitiveCharTag r (pw p (succ k)))
    Voronoi.primeZeros (coefficients A b χ) (canonicalSplitPrime M A) (canonicalSplitQuotient M A)
      M (pw p (succ k)) c₀ (parameters A G M (pw p (succ k))) ∈ theory D x := by
  have hr1 : le one r ∈ theory D x := ipra_fact [hr] => le_trans Common.one_le_two hr.andE₁
  have hR : le one (pw p (succ k)) ∈ theory D x :=
    ipra_fact [hp] => pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ k)
  exact (SplitFamily.primitiveCharTag_cyclicNormCharacter family hM hr hrM hR hdvd).primeZeros
    c₀ family hM hp hr1

#print axioms primitiveCharTag_cyclicNormCharacter_of_principal_one
#print axioms integralCycle_primitiveCharTag_cyclicNormCharacter
#print axioms integralCycle_primitiveCharTag_onEnlargedValues
#print axioms integralCycle_primitiveCharTag_card_le
#print axioms Conductor.cyclotomicOrder_primitiveCharTag_cyclicNormCharacter
#print axioms Conductor.cyclotomicOrder_primitiveCharTag_onEnlargedValues
#print axioms SplitFamily.integralCycle
#print axioms SplitFamily.primitiveCharTag_cyclicNormCharacter
#print axioms SplitFamily.primitiveCharTag_onEnlargedValues
#print axioms SplitFamily.primitiveCharTag_representedQuotient
#print axioms SplitFamily.primitiveCharTag_dvd_indexOrder
#print axioms SplitFamily.primitiveCharTag_primeZeros

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
