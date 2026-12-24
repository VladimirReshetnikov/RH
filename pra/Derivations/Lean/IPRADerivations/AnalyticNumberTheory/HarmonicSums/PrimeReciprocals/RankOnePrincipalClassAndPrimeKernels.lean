import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicContractionIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormTagsKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSpan
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderNormPresentation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.QuadraticCyclicExtensionBridge

/-! # Rank-one principal class triviality and prime-kernel zero-label tests

Proves in embedded iPRA (outside `GRH/` and `Riemann/`):

1. `weight_eq_of_matEq`: entrywise-equal integral square matrices have equal `weight`.
2. `rankOne_classIndex_eq_principal`: in any rank-1 order (`d = 1`), every full ideal
   has the same `classIndex` as the principal order `identityMat one`.
3. `CyclicInclusion.prime_kernel_zero_over_rankOne`: for any cyclic extension over a
   rank-1 base order (`q.d = one`), every paired kernel of prime degree coprime to `r`
   with trivial `NormTag` has joint norm-tag label `zero`.
4. Automatic `ClassPresentations` (`OrderProgram.enlarged_multiple`) and prime-kernel
   zero-label specializations for:
   - Gaussian (`TraceOrder.binary zero`, `modFourTag`, `k = 4 * classDenominator two p.enlarged.D`),
   - Imaginary quadratic (`RationalQuadratic.certificate c d`, `legendreNormTag d`,
     `k = d * classDenominator two p.enlarged.D`).

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.RationalAbsoluteProduct (abs_congr)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular (zeroMat zeroMat_at)
open LeanProofs.IPRA.Analysis.RationalBorderScale (border border_abs)
open LeanProofs.IPRA.Analysis.RationalCosetCode (code_zero_of_product latticeMem)
open LeanProofs.IPRA.Analysis.RationalDeterminantTransfer (absolute_weight)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_trans rationalEq_multiply_congr rationalEq_multiply_one_right)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne scalarZero)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect integer_mul integer_regular integer_zero)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLocalInversion (scaleMat scaleMat_at)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalOrthogonalBasis (natCode_inj vecZero)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalSingleBlock (one_by_one)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (isRatAlg_leftUnit regRep
  regRep_congr_matEq regRep_scale regRep_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.BoundedReflection (ex_cases ex_intro one_ne_zero)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.DiophantineNumberTheory.PairProduct (sqB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Rank-one orders have trivial class index
-- ============================================================================

/-- Entrywise-equal integral square matrices have equal `weight`. -/
theorem weight_eq_of_matEq {A B m : PTm n}
    (iA : Γ ⊢[PRAAx] integerRect A m m) (iB : Γ ⊢[PRAAx] integerRect B m m)
    (h : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] weight A m ≐ weight B m := by
  have wA := absolute_weight iA
  have wB := absolute_weight iB
  have habs := abs_congr (determinant_congr_matEq A B m h)
  exact natCode_inj (rationalEq_trans (rationalEq_symm wA) (rationalEq_trans habs wB))

private theorem weight_zeroMat_one :
    Γ ⊢[PRAAx] weight (zeroMat one one) one ≐ zero := by
  have iZ : Γ ⊢[PRAAx] integerRect (zeroMat one one) one one := integer_zero (Γ := Γ) one one
  have hZB : Γ ⊢[PRAAx] matEq (zeroMat one one) (border zero one) one one := by
    refine one_by_one (rationalEq_of_eq ?_)
    have hL : Γ ⊢[PRAAx] cell (zeroMat one one) zero zero ≐ scalarZero :=
      zeroMat_at one one zero zero (le_refl one) (le_refl one)
    have hR : Γ ⊢[PRAAx] cell (border zero one) zero zero ≐
        RationalArithmetic.multiply (natCode zero) scalarOne :=
      (scaleMat_at (natCode zero) (identityMat one) one one zero zero
        (le_refl one) (le_refl one)).eqTrans
        (RationalAlgebra.multiply_congr (.eqRefl _)
          (identityMat_diag one zero zero (le_refl one) (le_refl one) (.eqRefl _)))
    have hmul0 : Γ ⊢[PRAAx] RationalArithmetic.multiply (natCode zero) scalarOne ≐ scalarZero :=
      RationalDivision.multiply_zero_left scalarOne
    exact hL.eqTrans (hmul0.eqSymm.eqTrans hR.eqSymm)
  have habs := abs_congr (determinant_congr_matEq _ _ one hZB)
  have hval := rationalEq_trans (rationalEq_symm (absolute_weight iZ))
    (rationalEq_trans habs (border_abs zero one))
  exact (natCode_inj hval).eqTrans (Common.pw_zero_base (Common.pos_of_one_le (le_refl one)))

/-- Every full ideal of a rank-1 order (`d = 1`) has the same `classIndex` as the unit ideal. -/
theorem rankOne_classIndex_eq_principal {E e D A : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e one D)
    (a : Γ ⊢[PRAAx] fullIdeal E A one) :
    Γ ⊢[PRAAx] classIndex E e one D A ≐ classIndex E e one D (identityMat one) := by
  let s := cell A zero zero
  let X := matMul A e one one one
  have alg := ord.andE₁.andE₁.andE₁
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have iA := a.andE₁
  have hpos := a.andE₂.andE₁
  have iX : Γ ⊢[PRAAx] integerRect X one one := integer_mul iA ie
  have mX : Γ ⊢[PRAAx] latticeMem A one X :=
    code_zero_of_product iA hpos (le_refl one) iX ie (matEq_refl X one one)
  have hA_scale : Γ ⊢[PRAAx] matEq A (scaleMat s (identityMat one) one one) one one := by
    refine one_by_one ?_
    have hR : Γ ⊢[PRAAx] cell (scaleMat s (identityMat one) one one) zero zero ≐
        RationalArithmetic.multiply s scalarOne :=
      (scaleMat_at s (identityMat one) one one zero zero (le_refl one) (le_refl one)).eqTrans
        (RationalAlgebra.multiply_congr (.eqRefl s)
          (identityMat_diag one zero zero (le_refl one) (le_refl one) (.eqRefl _)))
    exact rationalEq_trans (rationalEq_symm (rationalEq_multiply_one_right s))
      (rationalEq_of_eq hR.eqSymm)
  have hX_scale : Γ ⊢[PRAAx] matEq X (scaleMat s e one one) one one :=
    ipra_chain matEq_trans [
      matMul_congr_left e one one one hA_scale,
      scaleMat_mul_right s (identityMat one) e one one one,
      scaleMat_congr_matEq (rationalEq_refl s) (matMul_id_left e one one)]
  have hreg : Γ ⊢[PRAAx] matEq (regRep E one X) A one one :=
    ipra_chain matEq_trans [
      regRep_congr_matEq hX_scale,
      regRep_scale s E one e,
      scaleMat_congr_matEq (rationalEq_refl s) (isRatAlg_leftUnit alg),
      matEq_symm hA_scale]
  have hnorm : Γ ⊢[PRAAx] norm E one X ≐ weight A one :=
    weight_eq_of_matEq (integer_regular base iX) iA hreg
  have hlive : Γ ⊢[PRAAx] neg (vecZero X one) := by
    refine .impI ?_
    let Δ := vecZero X one :: Γ
    have hreg0 : Δ ⊢[PRAAx] matEq (regRep E one X) (zeroMat one one) one one :=
      matEq_trans (regRep_congr_matEq
        (RationalPositiveDefiniteEquivalence.matEq_zeroMat_of_vecZero Prf.hyp0)) (regRep_zero E one)
    have hA0 : Δ ⊢[PRAAx] matEq A (zeroMat one one) one one :=
      matEq_trans (matEq_symm hreg.wk) hreg0
    have iZ : Δ ⊢[PRAAx] integerRect (zeroMat one one) one one := integer_zero (Γ := Δ) one one
    have hw0 : Δ ⊢[PRAAx] weight A one ≐ zero :=
      (weight_eq_of_matEq iA.wk iZ hA0).eqTrans (weight_zeroMat_one (Γ := Δ))
    exact one_ne_zero _ (le_antisymm (le_congr (.eqRefl one) hw0 hpos.wk) (zero_le one))
  have hrel := ideal_relative_exact ord a iX mX
  have hmul_eq : Γ ⊢[PRAAx] weight A one * relativeSize E A one X ≐ weight A one * one :=
    ipra_chain [hrel, hnorm, ← Common.mul_one_right (weight A one)]
  have hsize : Γ ⊢[PRAAx] relativeSize E A one X ≐ one :=
    Common.mul_cancel_eq (Common.pos_of_one_le hpos) hmul_eq
  exact classIndex_eq ord a (order_ideal ord) (unit_homothety ord a iX mX hsize hlive)

-- ============================================================================
-- Section 2: Prime-kernel zero-label test over any rank-1 base order
-- ============================================================================

/-- Over any rank-1 base order (`q.d = one`), every paired kernel of prime degree
coprime to `r` with trivial `NormTag` has joint norm-tag label `zero`. -/
theorem CyclicInclusion.prime_kernel_zero_over_rankOne
    {M : PRAModel} {x : M.V} {p q : OrderProgram}
    {S P I n' r k : PTm 1} {F : PTm 2} {T W R m H A U L : PTm 1}
    (c : CyclicInclusion M x p q S P I n')
    (hq : q.d = one)
    (t : NormTag M x p.enlarged.E p.d r F)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (hr : dvd r k ∈ theory M x)
    (pair : kernelPair p.enlarged.E p.enlarged.e p.d T W R m H A U L ∈ theory M x)
    (hp : prime (kernelDegree p.enlarged.E (identityMat p.d) p.d T m) ∈ theory M x)
    (cop : (gcd r (kernelDegree p.enlarged.E (identityMat p.d) p.d T m) ≐ one) ∈ theory M x)
    (value : (inst2 F (kernelDegree p.enlarged.E (identityMat p.d) p.d T m) (var 0) ≐
      inst2 F one (var 0)) ∈ theory M x) :
    let ν := cyclicReader p q (transportMatrix p p S) P n'
    let b := p.enlarged.normTags q.enlarged F ν n' k
    (b.label (b.shifted T m b.principal) ≐ zero) ∈ theory M x := by
  intro ν b
  have h := c.cyclic.relativeNorm
  have ord : orderData b.E b.e b.d b.D ∈ theory M x := h.source
  have live := ClassImage.principal_live (b := b) ord
  have hit := ClassImage.shifted_live ord pair live
  obtain ⟨u, v⟩ := h.unit_tags t pres hr
  have l := t.kernel pres h.source hr (ipra_fact [pair] => pair.andE₁)
    (ipra_fact [pair] => pair.andE₂.andE₂.andE₂.andE₁) cop
  have g := c.prime_kernel_tag pres pair hp
  have bK := ipra_fact [ordS := h.source, oS := h.order.source, pair] =>
    kernel_full ordS oS pair.andE₁ pair.andE₂.andE₂.andE₂.andE₁
  have j := c.contracted bK
  have unit : (classIndex q.enlarged.E q.enlarged.e q.d q.enlarged.D
      (contractedIdeal p q I (idealKernel p.enlarged.E (identityMat p.d) p.d T m)) ≐
      classIndex q.enlarged.E q.enlarged.e q.d q.enlarged.D (identityMat q.d)) ∈ theory M x := by
    have hqord : orderData q.enlarged.E q.enlarged.e one q.enlarged.D ∈ theory M x :=
      hq ▸ h.target
    have hj : fullIdeal q.enlarged.E
        (contractedIdeal p q I (idealKernel p.enlarged.E (identityMat p.d) p.d T m)) one ∈ theory M x :=
      hq ▸ j
    rw [hq]
    ipra_derive [hqord, hj]
    exact rankOne_classIndex_eq_principal hqord hj
  have same := (ClassImage.equal_tags ord hit live).mpr
    ⟨ipra_fact [l, value, u] => (l.eqTrans value).eqTrans u.eqSymm,
     ipra_fact [g, unit, v] => (g.eqTrans unit).eqTrans v.eqSymm⟩
  exact ipra_fact [ord, same] => same.eqTrans (ClassImage.label_principal (b := b) ord)

-- ============================================================================
-- Section 3: Automatic `ClassPresentations` and quadratic prime-kernel theorems
-- ============================================================================

private theorem dvd_mul_right_self (a b : PTm n) : Γ ⊢[PRAAx] dvd a (a * b) :=
  dvd_of_multiple (k := b) (.eqRefl (a * b))

private theorem gcd_four_of_rem_one {u : PTm n}
    (h : Γ ⊢[PRAAx] rem u (two * two) ≐ one) :
    Γ ⊢[PRAAx] gcd (two * two) u ≐ one := by
  have h4pos : Γ ⊢[PRAAx] two * two ≐ succ (pred (two * two)) :=
    Common.pos_of_one_le (Common.one_le_mul two two Common.one_le_two Common.one_le_two)
  have hdm := (div_mod_at (x := u) h4pos).andE₁
  have heq : Γ ⊢[PRAAx] u ≐ one + (two * two) * quo u (two * two) :=
    hdm.eqTrans ((congrAdd (.eqRefl _) h).eqTrans (add_comm _ _))
  have hgpos : Γ ⊢[PRAAx] gcd (two * two) u ≐ succ (pred (gcd (two * two) u)) := by
    refine .orE (zero_or_succ (gcd (two * two) u)) ?_ Prf.hyp0
    let Δ := (gcd (two * two) u ≐ zero) :: Γ
    have h4z : Δ ⊢[PRAAx] two * two ≐ zero :=
      gcd_eq_zero (Γ := Δ) (a := two * two) (b := u) Prf.hyp0
    exact .botE _ (succ_ne_zero (h4pos.wk.eqSymm.eqTrans h4z))
  have hdvd := gcd_dvd_at hgpos
  have hd1 : Γ ⊢[PRAAx] dvd (gcd (two * two) u) one :=
    dvd_sub_all (dvd_congr heq hdvd.andE₂) (dvd_mul_all _ hdvd.andE₁)
  exact dvd_antisymm hd1 (dvd_of_multiple (k := gcd (two * two) u) (one_mul _).eqSymm)

private theorem one_lt_four : Γ ⊢[PRAAx] lt one (two * two) := by
  have h2le4 : Γ ⊢[PRAAx] le two (two * two) :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (Common.mul_le_mul (le_refl two) Common.one_le_two)
  exact lt_of_lt_of_le (le_refl two) h2le4

private theorem inst2_modFourTag (u : PTm 1) :
    inst2 modFourTag u (var 0) = rem u (two * two) := by
  simp [inst2, modFourTag]

private theorem inst2_legendreNormTag_pub (d u : PTm 1) :
    inst2 (legendreNormTag d) u (var 0) = rb d u := by
  have hsub : (fun _ : Fin 1 => (var 0 : PTm 1)) = Syn.var := by
    funext i; rw [Fin.eq_zero i]
  simp [inst2, legendreNormTag, Syn.subst_shift, hsub, Syn.subst_id]

private theorem rb_one_of_prime_pub {d : PTm n} (hd : Γ ⊢[PRAAx] prime d) :
    Γ ⊢[PRAAx] rb d one ≐ one := by
  have h1lt : Γ ⊢[PRAAx] lt one d := hd.andE₁
  have hsq : Γ ⊢[PRAAx] rem (one * one) d ≐ rem one d :=
    congrAp2 remF (one_mul one) (.eqRefl d)
  have hbit : Γ ⊢[PRAAx] inst2 sqB one (pairT d one) ≐ one :=
    (DiophantineNumberTheory.PairProduct.sq_at one d one).eqTrans (eqb_of_eq hsq)
  have hne : Γ ⊢[PRAAx] neg (inst2 sqB one (pairT d one) ≐ zero) :=
    .impI (one_ne_zero _ (hbit.wk.eqSymm.eqTrans Prf.hyp0))
  have hex := ex_intro (f := sqB) hne h1lt
  exact .orE (ex_cases sqB d (pairT d one))
    (.botE _ (one_ne_zero _ (hex.wk.eqSymm.eqTrans Prf.hyp0))) Prf.hyp0

/-- Automatic `ProductCongruence` on the Gaussian maximal overorder at
`k := 4 * classDenominator 2 p.enlarged.D` via `OrderProgram.enlarged_multiple`. -/
theorem binaryZero_auto_normTags_productCongruence (M : PRAModel) (x : M.V) :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    let k := (two * two) * classDenominator p.d p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
    (p.enlarged.normTags seedOrderProgram.enlarged modFourTag ν two k).ProductCongruence M x k := by
  intro B₀ p k ν a u v ha hu hv heq
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    of_derivation .nil binaryZero_orderData
  have h4pos : le one (two * two) ∈ theory M x :=
    of_derivation .nil (Common.one_le_mul two two Common.one_le_two Common.one_le_two)
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord h4pos
  have h4k : dvd (two * two) k ∈ theory M x :=
    of_derivation .nil (dvd_mul_right_self (two * two) (classDenominator p.d p.enlarged.D))
  exact binaryZero_normTags_productCongruence M x pres h4k ha hu hv heq

/-- Every paired prime kernel of degree `≡ 1 (mod 4)` on the Gaussian maximal overorder
has joint mod-4 and relative-norm label `zero`. -/
theorem binaryZero_prime_kernel_zero (M : PRAModel) (x : M.V)
    {T W R m H A U L : PTm 1}
    (pair : kernelPair
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.E
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.e
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).d
      T W R m H A U L ∈ theory M x)
    (hp : prime (kernelDegree
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.E
      (identityMat (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).d)
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).d T m) ∈ theory M x)
    (hmod4 : (rem (kernelDegree
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.E
      (identityMat (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).d)
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).d T m)
      (two * two) ≐ one) ∈ theory M x) :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    let k := (two * two) * classDenominator p.d p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
    let b := p.enlarged.normTags seedOrderProgram.enlarged modFourTag ν two k
    (b.label (b.shifted T m b.principal) ≐ zero) ∈ theory M x := by
  intro B₀ p k ν b
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    of_derivation .nil binaryZero_orderData
  have h4pos : le one (two * two) ∈ theory M x :=
    of_derivation .nil (Common.one_le_mul two two Common.one_le_two Common.one_le_two)
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord h4pos
  have h4k : dvd (two * two) k ∈ theory M x :=
    of_derivation .nil (dvd_mul_right_self (two * two) (classDenominator p.d p.enlarged.D))
  have hcop : (gcd (two * two) (kernelDegree p.enlarged.E (identityMat p.d) p.d T m) ≐ one) ∈ theory M x := by
    ipra_derive [hmod4]; exact gcd_four_of_rem_one hmod4
  have hval : (inst2 modFourTag (kernelDegree p.enlarged.E (identityMat p.d) p.d T m) (var 0) ≐
      inst2 modFourTag one (var 0)) ∈ theory M x := by
    rw [inst2_modFourTag, inst2_modFourTag]
    ipra_derive [hmod4]
    exact hmod4.eqTrans (AnalyticNumberTheory.ConvolutionAssoc.rem_small one_lt_four).eqSymm
  exact CyclicInclusion.prime_kernel_zero_over_rankOne (binaryZero_cyclicInclusion M x) rfl
    (binaryZero_enlarged_normTag_at_dim M x) pres h4k pair hp hcop hval

/-- Automatic `ProductCongruence` on an imaginary quadratic maximal overorder at
`k := d * classDenominator 2 p.enlarged.D` via `OrderProgram.enlarged_multiple`. -/
theorem quadratic_auto_normTags_productCongruence (M : PRAModel) (x : M.V) {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (hodd : (par d ≐ one) ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    (p.enlarged.normTags seedOrderProgram.enlarged (legendreNormTag d) ν two k).ProductCongruence M x k := by
  intro p k ν a u v ha hu hv heq
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  have hdpos : le one d ∈ theory M x := by
    ipra_derive [hd]; exact le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have hdk : dvd d k ∈ theory M x :=
    of_derivation .nil (dvd_mul_right_self d (classDenominator two p.enlarged.D))
  exact quadratic_normTags_productCongruence M x hd hodd disc pres hdk ha hu hv heq

/-- Every paired prime kernel of degree coprime to `d` with `rb d deg = 1` on an imaginary
quadratic maximal overorder (`d` odd prime, `d + 1 = 4c`) has joint Legendre-symbol and
relative-norm label `zero`. -/
theorem quadratic_prime_kernel_zero (M : PRAModel) (x : M.V) {c d : PTm 1}
    {T W R m H A U L : PTm 1}
    (hd : prime d ∈ theory M x)
    (hodd : (par d ≐ one) ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x)
    (pair : kernelPair
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.E
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.e
      two T W R m H A U L ∈ theory M x)
    (hp : prime (kernelDegree
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.E
      (identityMat two) two T m) ∈ theory M x)
    (hcop : (gcd d (kernelDegree
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.E
      (identityMat two) two T m) ≐ one) ∈ theory M x)
    (hleg : (rb d (kernelDegree
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.E
      (identityMat two) two T m) ≐ one) ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let b := p.enlarged.normTags seedOrderProgram.enlarged (legendreNormTag d) ν two k
    (b.label (b.shifted T m b.principal) ≐ zero) ∈ theory M x := by
  intro p k ν b
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  have hdpos : le one d ∈ theory M x := by
    ipra_derive [hd]; exact le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have hdk : dvd d k ∈ theory M x :=
    of_derivation .nil (dvd_mul_right_self d (classDenominator two p.enlarged.D))
  have hval : (inst2 (legendreNormTag d)
      (kernelDegree p.enlarged.E (identityMat two) two T m) (var 0) ≐
      inst2 (legendreNormTag d) one (var 0)) ∈ theory M x := by
    rw [inst2_legendreNormTag_pub, inst2_legendreNormTag_pub]
    ipra_derive [hd, hleg]
    exact hleg.eqTrans (rb_one_of_prime_pub hd).eqSymm
  exact CyclicInclusion.prime_kernel_zero_over_rankOne (quadratic_cyclicInclusion M x disc) rfl
    (quadratic_enlarged_normTag M x hd hodd disc) pres hdk pair hp hcop hval

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
