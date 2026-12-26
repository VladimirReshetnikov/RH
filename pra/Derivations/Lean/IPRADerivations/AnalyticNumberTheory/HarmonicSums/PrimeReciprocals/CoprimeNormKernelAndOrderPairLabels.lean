import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicCompletionAndClassImageCompletion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeNormSplit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeKernelDegree
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassProductNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeIdealBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImageLabel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLabelQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalHomothety
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImageHomothety

/-! # Coprime-norm adjugate kernels and concrete `PairLabels` for `ClassImage`

1. **Section 1 (`CoprimeNormKernelIdeals`)**:
   - `coprimeNormKernel`, `coprimeNormClass`, `subst_coprimeNormKernel`, `subst_coprimeNormClass`
   - `order_mem_of_integer`, `scalar_natCode_mul`, `gcd_pow_mul_eq_self`, `dvd_alg_of_coprime_scale`
   - `coprimeNormKernel_pair`, `coprimeNormKernel_full`, `coprimeNormClass_active`
   - `coprimeNormKernel_weight`, `coprimeNormKernel_degree_on`
   - `coprimeNormKernel_mem_iff`

2. **Section 2 (`CoprimeNormKernelInvarianceAndPairLabels`)**:
   - `coprimeNormClass_of_norm_eq` (principal ideal case `N(W) = m`)
   - `coprimeNormClass_transport` (square-shift invariance `Y = X + r^2 D`)
   - `coprimeNormClass_principal_triple` (via nested `idealKernel` + `ClassPresentations.shift` + `coprime_kernel_degree`)
   - `ClassImage.pairReader`, `ClassImage.PairRelation`, `ClassImage.pairReader_at`
   - `ClassImage.ProductCongruence.pairLabels`
   - `ClassImage.pairReader_unit`
   - `ClassPresentations.represented_coprime`, `ClassImage.ProductCongruence.represented_at`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (inverseResidue)
open LeanProofs.IPRA.Analysis.RationalAlgebraQuotient (scalar sound view)
open LeanProofs.IPRA.Analysis.RationalBoundedInputs
  (PairLabels ReductionAt accepted element principalRelation represented store
   subst_accepted subst_element)
open LeanProofs.IPRA.Analysis.RationalCosetCode
  (code_zero_of_product latticeMem weight_id)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalGaugeMinimum (image_adjugate)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect integer_add integer_mul integer_neg integer_regular)
open LeanProofs.IPRA.Analysis.RationalLevelBasis (cancel_scale)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_refl matEq_symm matEq_trans matMul matMul_id_left subst_identityMat)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_one)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_congr nat_scale_mul)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (algMul)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular (matAdd matNeg zeroMat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_dvd_left coprime_mul coprime_one coprime_pow_left coprime_pow_right)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Coprime-norm adjugate kernel ideals
-- ============================================================================

section CoprimeNormKernelIdeals

/-- The ideal kernel of multiplication by `unitInverse E e d X` modulo `r` inside the order. -/
def coprimeNormKernel {n : ℕ} (E e d r X : PTm n) : PTm n :=
  idealKernel E (identityMat d) d (unitInverse E e d X) r

/-- The canonical class index of `coprimeNormKernel E e d r X`. -/
def coprimeNormClass {n : ℕ} (E e d D r X : PTm n) : PTm n :=
  classIndex E e d D (coprimeNormKernel E e d r X)

ipra_subst coprimeNormKernel [subst_idealKernel, subst_identityMat, subst_unitInverse]
ipra_subst coprimeNormClass [subst_classIndex, subst_coprimeNormKernel]

theorem coprimeNormClass_congr_r {n : ℕ} {Γ : List (Fm PTm n)} {E e d D r s X : PTm n}
    (hrs : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] coprimeNormClass E e d D r X ≐ coprimeNormClass E e d D s X :=
  eqSubst1_of_eq
    (coprimeNormClass (Syn.shift E) (Syn.shift e) (Syn.shift d) (Syn.shift D)
      (Syn.shift r) (Syn.shift X) ≐
     coprimeNormClass (Syn.shift E) (Syn.shift e) (Syn.shift d) (Syn.shift D)
      (var 0) (Syn.shift X))
    (by simp only [Fm.subst, subst_coprimeNormClass, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift])
    (by simp only [Fm.subst, subst_coprimeNormClass, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift])
    hrs (.eqRefl (coprimeNormClass E e d D r X))

theorem kernelAddress_congr_arg {n : ℕ} {Γ : List (Fm PTm n)} {E e d D T m a b : PTm n}
    (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] kernelAddress E e d D T m a ≐ kernelAddress E e d D T m b :=
  eqSubst1_of_eq
    (kernelAddress (Syn.shift E) (Syn.shift e) (Syn.shift d) (Syn.shift D)
      (Syn.shift T) (Syn.shift m) (Syn.shift a) ≐
     kernelAddress (Syn.shift E) (Syn.shift e) (Syn.shift d) (Syn.shift D)
      (Syn.shift T) (Syn.shift m) (var 0))
    (by simp only [Fm.subst, subst_kernelAddress, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift])
    (by simp only [Fm.subst, subst_kernelAddress, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift])
    hab (.eqRefl (kernelAddress E e d D T m a))

/-- Every integral column belongs to the identity lattice. -/
theorem order_mem_of_integer {n : ℕ} {Γ : List (Fm PTm n)} {d Y : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] latticeMem (identityMat d) d Y :=
  code_zero_of_product (RationalIntegralBlocks.integer_identity d)
    (le_congr (.eqRefl one) (weight_id d).eqSymm (le_refl one)) hd iy iy
    (matEq_symm (matMul_id_left Y d one))

/-- Splitting a natural product inside `RationalAlgebraQuotient.scalar`. -/
theorem scalar_natCode_mul {n : ℕ} {Γ : List (Fm PTm n)} {E e d : PTm n}
    (c : Γ ⊢[PRAAx] RationalStarAlgebraTraceForm.isCommRatAlg E e d) (a b : PTm n) :
    scalar c (natCode (a * b)) = scalar c (natCode a) * scalar c (natCode b) := by
  unfold scalar
  rw [← sound c (nat_scale_mul a b e d one), RationalAlgebraQuotient.view_scale]
  rfl

/-- For `1 ≤ r`, `1 ≤ d`, and `gcd r q = 1`, we have `gcd (r^d) (r * q) = r`. -/
theorem gcd_pow_mul_eq_self {n : ℕ} {Γ : List (Fm PTm n)} {r q d : PTm n}
    (hr : Γ ⊢[PRAAx] le one r) (hd : Γ ⊢[PRAAx] le one d)
    (hcop : Γ ⊢[PRAAx] gcd r q ≐ one) :
    Γ ⊢[PRAAx] gcd (pw r d) (r * q) ≐ r := by
  have hrpos := Common.pos_of_one_le hr
  have hdpos := Common.pos_of_one_le hd
  let p := pw r (pred d)
  have hpow : Γ ⊢[PRAAx] pw r d ≐ r * p :=
    (congrAp2 powF hdpos (.eqRefl r)).eqTrans
      ((pw_succ r (pred d)).eqTrans (mul_comm _ r))
  have hcop_pow : Γ ⊢[PRAAx] gcd p q ≐ one := coprime_pow_left hcop (pred d)
  let g := gcd (r * p) (r * q)
  have hrg : Γ ⊢[PRAAx] dvd r g :=
    gcd_greatest_of_dvd (dvd_of_multiple (k := p) (.eqRefl _))
      (dvd_of_multiple (k := q) (.eqRefl _))
  have hg_eq : Γ ⊢[PRAAx] g ≐ r * quo g r := factor_of_dvd hrg
  have gd := Gcd.gcd_dvd_all (Γ := Γ) (r * p) (r * q)
  have ht1 : Γ ⊢[PRAAx] dvd (quo g r) p :=
    dvd_of_multiple (k := quo (r * p) g)
      (mul_eq_cancel_at hrpos
        ((factor_of_dvd gd.andE₁).eqTrans ((congrMul hg_eq (.eqRefl _)).eqTrans (mul_assoc _ _ _))))
  have ht2 : Γ ⊢[PRAAx] dvd (quo g r) q :=
    dvd_of_multiple (k := quo (r * q) g)
      (mul_eq_cancel_at hrpos
        ((factor_of_dvd gd.andE₂).eqTrans ((congrMul hg_eq (.eqRefl _)).eqTrans (mul_assoc _ _ _))))
  have ht_one : Γ ⊢[PRAAx] dvd (quo g r) one :=
    dvd_congr hcop_pow (gcd_greatest_of_dvd ht1 ht2)
  have hgr : Γ ⊢[PRAAx] dvd g r :=
    dvd_congr (Common.mul_one_right r)
      (dvd_congr_left hg_eq.eqSymm (dvd_mul_pair (dvd_refl r) ht_one))
  exact (Gcd.congrGcd hpow (.eqRefl (r * q))).eqTrans (dvd_antisymm hgr hrg)

/-- Algebraic Bézout cancellation: if `q * W = r * V` with `1 ≤ r`, `1 ≤ q`, and `gcd r q = 1`,
then `W = r * U` for an integral column `U`. -/
theorem dvd_alg_of_coprime_scale {M : PRAModel} {x : M.V} {E e d D r q W V : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (hr : le one r ∈ theory M x)
    (hcop : (gcd r q ≐ one) ∈ theory M x)
    (iw : integerRect W d one ∈ theory M x) (iv : integerRect V d one ∈ theory M x)
    (heq : matEq (scaleMat (natCode q) W d one) (scaleMat (natCode r) V d one) d one
      ∈ theory M x) :
    ∃ U, integerRect U d one ∈ theory M x ∧
      matEq W (scaleMat (natCode r) U d one) d one ∈ theory M x := by
  have hs := ipra_fact [hr] => lt_or_eq_of_le hr
  rcases Foundations.GeneratedModels.mem_or_iff.mp hs with big | r_one
  · have sep := ipra_fact [ord, big, hcop] =>
      coprime_separation ord ord.andE₂.andE₂.andE₁ ord.andE₂.andE₂.andE₁ big (Gcd.coprime_symm hcop)
    let a := inverseResidue q r
    let b := quo (q * a) r
    have hsplit : matEq (matAdd (scaleMat (natCode q) (scaleMat (natCode a) e d one) d one)
        (scaleMat (natCode r) (matNeg (scaleMat (natCode b) e d one) d one) d one) d one) e d one
        ∈ theory M x :=
      ipra_fact [sep] => sep.andE₂.andE₂.andE₂.andE₂.andE₁
    let U := matAdd (scaleMat (natCode a) V d one)
      (matNeg (scaleMat (natCode b) W d one) d one) d one
    refine ⟨U, ipra_fact [iv, iw] => integer_add (integer_scale a iv) (integer_neg (integer_scale b iw)), ?_⟩
    ipra_derive [ord, hsplit, heq]
    have c := ord.andE₁.andE₁
    dsimp only [U]
    ipra_alg_expr c with [hsplit, heq]
    linear_combination scalar c (natCode a) * heq - view c W * hsplit
  · refine ⟨W, iw, ?_⟩
    ipra_derive [r_one]
    exact matEq_symm (matEq_trans (nat_scale_congr W d one r_one.eqSymm) (scaleMat_one W d one))

section CoprimeNormKernelProperties

variable {M : PRAModel} {x : M.V} {E e d D r X Z : PTm 1}

/-- Extract the four arithmetic facts from `good r (norm E d X)`. -/
private theorem unpack_good {r a : PTm 1} (ok : good r a ∈ theory M x) :
    le one r ∈ theory M x ∧ le one (quo a r) ∈ theory M x ∧
      (a ≐ r * quo a r) ∈ theory M x ∧ (gcd r (quo a r) ≐ one) ∈ theory M x :=
  ⟨ipra_fact [ok] => ok.andE₁,
   ipra_fact [ok] => ok.andE₂.andE₁,
   ipra_fact [ok] => ok.andE₂.andE₂.andE₁,
   ipra_fact [ok] => ok.andE₂.andE₂.andE₂⟩

/-- `X · unitInverse E e d X = r · (quo (norm E d X) r · e)`. -/
private theorem adjugate_factor (ord : orderData E e d D ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (ok : good r (norm E d X) ∈ theory M x) :
    let q := quo (norm E d X) r
    let X' := unitInverse E e d X
    let G := scaleMat (natCode q) e d one
    integerRect X' d one ∈ theory M x ∧
      integerRect G d one ∈ theory M x ∧
      matEq (algMul E d X X') (scaleMat (natCode r) G d one) d one ∈ theory M x ∧
      (gcd r (norm E d G) ≐ one) ∈ theory M x := by
  intro q X' G
  obtain ⟨hr, hq, heq_n, hcop⟩ := unpack_good ok
  have hnx : le one (norm E d X) ∈ theory M x :=
    ipra_fact [hr, hq, heq_n] => le_congr (.eqRefl one) heq_n.eqSymm (Common.one_le_mul _ _ hr hq)
  have ix' : integerRect X' d one ∈ theory M x :=
    ipra_fact [ord, ix, hnx] =>
      integer_mul (RationalIntegralAdjugate.integral (integer_regular ord.andE₂.andE₁ ix) hnx)
        ord.andE₂.andE₂.andE₁
  have ig : integerRect G d one ∈ theory M x :=
    ipra_fact [ord] => integer_scale q ord.andE₂.andE₂.andE₁
  have hmul : matEq (algMul E d X X') (scaleMat (natCode r) G d one) d one ∈ theory M x := by
    ipra_derive [ord, ix, hnx, heq_n]
    exact matEq_trans (image_adjugate e (integer_regular ord.andE₂.andE₁ ix) hnx)
      (matEq_trans (nat_scale_congr e d one heq_n) (matEq_symm (nat_scale_mul r q e d one)))
  have hnormG : (norm E d G ≐ pw q d) ∈ theory M x := by
    ipra_derive [ord]
    have base := ord.andE₂.andE₁
    have ie := ord.andE₂.andE₂.andE₁
    exact (norm_scale (c := q) base ie (matEq_refl G d one)).eqTrans
      ((congrMul (.eqRefl _) (norm_unit ord.andE₁.andE₁.andE₁ base ie)).eqTrans
        (Common.mul_one_right _))
  have hcopG : (gcd r (norm E d G) ≐ one) ∈ theory M x :=
    ipra_fact [hcop, hnormG] =>
      (Gcd.congrGcd (.eqRefl r) hnormG).eqTrans (coprime_pow_right hcop d)
  exact ⟨ix', ig, hmul, hcopG⟩

theorem coprimeNormKernel_pair (ord : orderData E e d D ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (ok : good r (norm E d X) ∈ theory M x) :
    ∃ P Q, kernelPair E e d (unitInverse E e d X) X
      (scaleMat (natCode (quo (norm E d X) r)) e d one) r Q
      (zeroMat d one) (zeroMat d one) P ∈ theory M x := by
  obtain ⟨hr, _, _, _⟩ := unpack_good ok
  obtain ⟨ix', ig, hmul, hcopG⟩ := adjugate_factor ord ix ok
  obtain ⟨P, Q, ip, iq, hsplit⟩ := coprime_norm_split ord hr ig hcopG
  refine ⟨P, Q, ?_⟩
  ipra_derive [ord, hr, ix, ix', ig, hmul, ip, iq, hsplit]
  exact coprime_kernel_pair ord hr ix ix' ig hmul ip iq hsplit

theorem coprimeNormKernel_full (ord : orderData E e d D ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (ok : good r (norm E d X) ∈ theory M x) :
    fullIdeal E (coprimeNormKernel E e d r X) d ∈ theory M x := by
  obtain ⟨hr, _, _, _⟩ := unpack_good ok
  obtain ⟨ix', _, _, _⟩ := adjugate_factor ord ix ok
  exact ipra_fact [ord, ix', hr] => kernel_full ord (order_ideal ord) ix' hr

theorem coprimeNormClass_active (ord : orderData E e d D ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (ok : good r (norm E d X) ∈ theory M x) :
    (classBit E e d D (coprimeNormClass E e d D r X) ≐ one) ∈ theory M x := by
  have hf := coprimeNormKernel_full ord ix ok
  exact ipra_fact [ord, hf] => (class_list ord hf).andE₂.andE₁

theorem coprimeNormKernel_degree_on {A : PTm 1} (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (ok : good r (norm E d X) ∈ theory M x) :
    (kernelDegree E A d (unitInverse E e d X) r ≐ r) ∈ theory M x := by
  obtain ⟨hr, _, heq_n, hcop⟩ := unpack_good ok
  obtain ⟨ix', ig, hmul, hcopG⟩ := adjugate_factor ord ix ok
  obtain ⟨P, Q, ip, iq, hsplit⟩ := coprime_norm_split ord hr ig hcopG
  ipra_derive [ord, a, hr, ix, ix', ig, hmul, hcopG, ip, iq, hsplit, heq_n, hcop]
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  exact (coprime_kernel_degree ord a hr ix ix' ig hmul hcopG ip iq hsplit).eqTrans
    ((Gcd.congrGcd (.eqRefl (pw r d)) heq_n).eqTrans (gcd_pow_mul_eq_self hr hd hcop))

theorem coprimeNormKernel_weight (ord : orderData E e d D ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (ok : good r (norm E d X) ∈ theory M x) :
    (weight (coprimeNormKernel E e d r X) d ≐ r) ∈ theory M x := by
  obtain ⟨hr, _, _, _⟩ := unpack_good ok
  obtain ⟨ix', _, _, _⟩ := adjugate_factor ord ix ok
  have hdeg := coprimeNormKernel_degree_on ord (ipra_fact [ord] => order_ideal ord) ix ok
  exact ipra_fact [ord, ix', hr, hdeg] =>
    (order_kernel_weight ord ix' hr).eqTrans hdeg

theorem coprimeNormKernel_mem_iff (ord : orderData E e d D ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (ok : good r (norm E d X) ∈ theory M x)
    (iz : integerRect Z d one ∈ theory M x) :
    InIdeal M x (coprimeNormKernel E e d r X) d Z ↔
      ∃ V, integerRect V d one ∈ theory M x ∧
        matEq (algMul E d (unitInverse E e d X) Z) (scaleMat (natCode r) V d one) d one
          ∈ theory M x := by
  obtain ⟨hr, _, _, _⟩ := unpack_good ok
  obtain ⟨ix', _, _, _⟩ := adjugate_factor ord ix ok
  constructor
  · intro hz
    have h := ipra_fact [ord, ix', hr, iz, mz := hz.member] =>
      kernel_image ord (order_ideal ord) ix' hr iz mz
    exact ⟨kernelValue E (identityMat d) d (unitInverse E e d X) r Z,
      ipra_fact [h] => h.andE₂.andE₁,
      ipra_fact [h] => h.andE₂.andE₂.andE₂⟩
  · rintro ⟨V, iv, heq⟩
    refine ⟨iz, ?_⟩
    ipra_derive [ord, ix', hr, iz, iv, heq]
    have hd := ord.andE₂.andE₂.andE₂.andE₂
    exact kernel_member ord (order_ideal ord) ix' hr iz (order_mem_of_integer hd iz)
      iv (order_mem_of_integer hd iv) heq

end CoprimeNormKernelProperties

end CoprimeNormKernelIdeals

-- ============================================================================
-- Section 2: Principal, square-shift, triple-relation laws & PairLabels
-- ============================================================================

section CoprimeNormKernelInvarianceAndPairLabels

variable {M : PRAModel} {x : M.V} {E e d D k r s h u W X Y Z : PTm 1}

/-- If a full ideal `K` contains `W * O` (for integral `W` with `norm W = m ≥ 1`) and has
`weight K = m`, then `classIndex K = classIndex (identityMat d)`. -/
private theorem classIndex_principal_of_contains
    {K W m : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (hK : fullIdeal E K d ∈ theory M x)
    (iw : integerRect W d one ∈ theory M x)
    (hm : le one m ∈ theory M x)
    (hnm : (norm E d W ≐ m) ∈ theory M x)
    (hwt : (weight K d ≐ m) ∈ theory M x)
    (hsub : ∀ {V}, integerRect V d one ∈ theory M x → InIdeal M x K d (algMul E d W V)) :
    (classIndex E e d D K ≐ classIndex E e d D (identityMat d)) ∈ theory M x := by
  have hO : fullIdeal E (identityMat d) d ∈ theory M x := ipra_fact [ord] => order_ideal ord
  have hlive : neg (RationalOrthogonalBasis.vecZero W d) ∈ theory M x := by
    ipra_derive [ord, iw, hm, hnm]
    have pos := le_congr (.eqRefl one) hnm.eqSymm hm
    exact .impI ((OrderTactics.ne_zero_of_one_le pos).wk.impE
      (norm_of_zero ord.andE₂.andE₁.wk iw.wk ord.andE₂.andE₂.andE₂.andE₂.wk Prf.hyp0))
  have hmul_full : fullIdeal E (multiplied E (identityMat d) d W) d ∈ theory M x :=
    ipra_fact [ord, hO, iw, hlive] => multiplied_full ord hO iw hlive
  have hwm : (weight (multiplied E (identityMat d) d W) d ≐ weight K d) ∈ theory M x :=
    ipra_fact [ord, iw, hnm, hwt] =>
      ((RationalCosetCode.weight_mul (integer_regular ord.andE₂.andE₁ iw)
        (RationalIntegralBlocks.integer_identity d)).eqSymm.eqTrans
        ((congrMul hnm (weight_id d)).eqTrans (Common.mul_one_right m))).eqTrans hwt.eqSymm
  have hinc : ∀ {Z}, InIdeal M x (multiplied E (identityMat d) d W) d Z →
      InIdeal M x K d Z := by
    intro Z hz
    obtain ⟨iz, V, hv, heq⟩ := (in_multiplied_iff ord hO iw hlive).mp hz
    exact (hsub hv.integral).congr ord hK iz (ipra_fact [heq] => matEq_symm heq)
  have hcol := columns_of_members ord hmul_full hinc
  have h1 : (classIndex E e d D (multiplied E (identityMat d) d W) ≐
      classIndex E e d D K) ∈ theory M x :=
    class_of_inclusion (q := ⟨E, e, d, D⟩) ord hK hmul_full hcol (ipra_fact [hwm] => hwm.eqSymm)
  have h2 : (classIndex E e d D (multiplied E (identityMat d) d W) ≐
      classIndex E e d D (identityMat d)) ∈ theory M x :=
    ipra_fact [ord, hO, iw, hlive] => multiplied_class ord hO iw hlive
  exact ipra_fact [h1, h2] => h1.eqSymm.eqTrans h2

/-- When `norm E d W = m` (`1 ≤ m`), `coprimeNormKernel E e d m W` is homothetic to the order
(its class is the principal class). -/
theorem coprimeNormClass_of_norm_eq {m : PTm 1} (ord : orderData E e d D ∈ theory M x)
    (iw : integerRect W d one ∈ theory M x) (hm : le one m ∈ theory M x)
    (hnm : (norm E d W ≐ m) ∈ theory M x) :
    (coprimeNormClass E e d D m W ≐ classIndex E e d D (identityMat d)) ∈ theory M x := by
  have ok : good m (norm E d W) ∈ theory M x :=
    ipra_fact [hm, hnm] =>
      DiophantineNumberTheory.CoprimeFactor.good_of_split hm (le_refl one)
        (hnm.eqTrans (Common.mul_one_right m).eqSymm) (coprime_one m)
  have hK := coprimeNormKernel_full ord iw ok
  have hwt := coprimeNormKernel_weight ord iw ok
  have hww' : matEq (algMul E d W (unitInverse E e d W)) (scaleMat (natCode m) e d one) d one
      ∈ theory M x := by
    ipra_derive [ord, iw, hm, hnm]
    have hnw := le_congr (.eqRefl one) hnm.eqSymm hm
    exact matEq_trans (image_adjugate e (integer_regular ord.andE₂.andE₁ iw) hnw)
      (nat_scale_congr e d one hnm)
  refine classIndex_principal_of_contains ord hK iw hm hnm hwt ?_
  intro V iv
  have iwv : integerRect (algMul E d W V) d one ∈ theory M x :=
    ipra_fact [ord, iw, iv] => integer_product ord.andE₂.andE₁ iw iv
  refine (coprimeNormKernel_mem_iff ord iw ok iwv).mpr ⟨V, iv, ?_⟩
  ipra_derive [ord, hww']
  have c := ord.andE₁.andE₁
  ipra_alg_expr c with [hww']
  linear_combination hww' * view c V

/-- Square-shift invariance: `Y = X + r^2 D` with `s = r` preserves `coprimeNormClass`. -/
theorem coprimeNormClass_transport {s X Y D₀ : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (hs : (s ≐ r) ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (okX : good r (norm E d X) ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) (okY : good s (norm E d Y) ∈ theory M x)
    (id0 : integerRect D₀ d one ∈ theory M x)
    (hshift : matEq Y (matAdd X (scaleMat (natCode (r * r)) D₀ d one) d one) d one
      ∈ theory M x) :
    (coprimeNormClass E e d D r X ≐ coprimeNormClass E e d D s Y) ∈ theory M x := by
  have okY' : good r (norm E d Y) ∈ theory M x := by
    ipra_derive [hs, okY]
    ipra_rw [hs] at okY using [DiophantineNumberTheory.CoprimeFactor.subst_good]
    exact okY
  obtain ⟨hr, hqX, hneX, _⟩ := unpack_good okX
  obtain ⟨_, hqY, hneY, hcopY⟩ := unpack_good okY'
  obtain ⟨ix', _, _, _⟩ := adjugate_factor ord ix okX
  obtain ⟨iy', _, _, _⟩ := adjugate_factor ord iy okY'
  let qX := quo (norm E d X) r
  let qY := quo (norm E d Y) r
  let U := matAdd (scaleMat (natCode qX) e d one)
    (scaleMat (natCode r) (algMul E d (unitInverse E e d X) D₀) d one) d one
  have iu : integerRect U d one ∈ theory M x :=
    ipra_fact [ord, ix', id0] =>
      integer_add (integer_scale qX ord.andE₂.andE₂.andE₁)
        (integer_scale r (integer_product ord.andE₂.andE₁ ix' id0))
  have hxy : matEq (algMul E d (unitInverse E e d X) Y) (scaleMat (natCode r) U d one) d one
      ∈ theory M x := by
    ipra_derive [ord, ix, hr, hqX, hneX, hshift]
    have c := ord.andE₁.andE₁
    have hnx :=
      le_congr (.eqRefl one) hneX.eqSymm (Common.one_le_mul _ _ hr hqX)
    have hxx' : _ ⊢[PRAAx] matEq (algMul E d (unitInverse E e d X) X) (scaleMat (natCode (r * qX)) e d one) d one :=
      matEq_trans (algMul_comm c (unitInverse E e d X) X)
      (matEq_trans (image_adjugate e (integer_regular ord.andE₂.andE₁ ix) hnx)
        (nat_scale_congr e d one hneX))
    dsimp only [U]
    ipra_alg_expr c with [hxx', hshift]
    rw [scalar_natCode_mul c r qX] at hxx'
    rw [scalar_natCode_mul c r r] at hshift
    linear_combination view c (unitInverse E e d X) * hshift + hxx'
  have hinc : ∀ {Z}, InIdeal M x (coprimeNormKernel E e d r Y) d Z →
      InIdeal M x (coprimeNormKernel E e d r X) d Z := by
    intro Z hz
    obtain ⟨V, iv, hyv⟩ := (coprimeNormKernel_mem_iff ord iy okY' hz.integral).mp hz
    have hscaled : matEq (scaleMat (natCode qY) (algMul E d (unitInverse E e d X) Z) d one)
        (scaleMat (natCode r) (algMul E d U V) d one) d one ∈ theory M x := by
      ipra_derive [ord, iy, hneY, hr, hqY, hxy, hyv]
      have c := ord.andE₁.andE₁
      have hny :=
        le_congr (.eqRefl one) hneY.eqSymm (Common.one_le_mul _ _ hr hqY)
      have hyy' : _ ⊢[PRAAx] matEq (algMul E d Y (unitInverse E e d Y)) (scaleMat (natCode (r * qY)) e d one) d one :=
        matEq_trans (image_adjugate e (integer_regular ord.andE₂.andE₁ iy) hny)
        (nat_scale_congr e d one hneY)
      apply cancel_scale hr
      ipra_alg_expr c with [hyy', hxy, hyv]
      rw [scalar_natCode_mul c r qY] at hyy'
      linear_combination -hyy' * (view c (unitInverse E e d X) * view c Z)
        + hxy * (view c (unitInverse E e d Y) * view c Z)
        + (scalar c (natCode r) * view c U) * hyv
    have iw1 : integerRect (algMul E d (unitInverse E e d X) Z) d one ∈ theory M x :=
      ipra_fact [ord, ix', iz := hz.integral] => integer_product ord.andE₂.andE₁ ix' iz
    have iv1 : integerRect (algMul E d U V) d one ∈ theory M x :=
      ipra_fact [ord, iu, iv] => integer_product ord.andE₂.andE₁ iu iv
    obtain ⟨U', iu', heq⟩ := dvd_alg_of_coprime_scale ord hr hcopY iw1 iv1 hscaled
    exact (coprimeNormKernel_mem_iff ord ix okX hz.integral).mpr ⟨U', iu', heq⟩
  have hKX := coprimeNormKernel_full ord ix okX
  have hKY := coprimeNormKernel_full ord iy okY'
  have hcol := columns_of_members ord hKY hinc
  have hwt : (weight (coprimeNormKernel E e d r Y) d ≐
      weight (coprimeNormKernel E e d r X) d) ∈ theory M x :=
    ipra_fact [wY := coprimeNormKernel_weight ord iy okY',
               wX := coprimeNormKernel_weight ord ix okX] => wY.eqTrans wX.eqSymm
  have heq_cls : (coprimeNormClass E e d D r Y ≐ coprimeNormClass E e d D r X) ∈ theory M x :=
    class_of_inclusion (q := ⟨E, e, d, D⟩) ord hKX hKY hcol (ipra_fact [hwt] => hwt.eqSymm)
  have hs_cls : (coprimeNormClass E e d D r Y ≐ coprimeNormClass E e d D s Y) ∈ theory M x :=
    ipra_fact [hs] => coprimeNormClass_congr_r (E := E) (e := e) (d := d) (D := D) (X := Y) hs.eqSymm
  exact ipra_fact [heq_cls, hs_cls] => heq_cls.eqSymm.eqTrans hs_cls

private theorem adj_mul_scale {n : ℕ} {Γ : List (Fm PTm n)} {E e d D r q X : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (hnx : Γ ⊢[PRAAx] le one (norm E d X)) (heq : Γ ⊢[PRAAx] norm E d X ≐ r * q) :
    Γ ⊢[PRAAx] matEq (algMul E d X (unitInverse E e d X)) (scaleMat (natCode (r * q)) e d one) d one :=
  matEq_trans (image_adjugate e (integer_regular ord.andE₂.andE₁ ix) hnx)
    (nat_scale_congr e d one heq)

private theorem step_adj {n : ℕ} {Γ : List (Fm PTm n)} {E e d r q X A A1 : PTm n}
    (c : Γ ⊢[PRAAx] RationalStarAlgebraTraceForm.isCommRatAlg E e d)
    (hr : Γ ⊢[PRAAx] le one r)
    (hxx : Γ ⊢[PRAAx] matEq (algMul E d X (unitInverse E e d X))
      (scaleMat (natCode (r * q)) e d one) d one)
    (heq : Γ ⊢[PRAAx] matEq (algMul E d (unitInverse E e d X) A)
      (scaleMat (natCode r) A1 d one) d one) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode q) A d one) (algMul E d X A1) d one := by
  apply cancel_scale hr
  ipra_alg_expr c with [hxx, heq]
  rw [scalar_natCode_mul c r q] at hxx
  linear_combination -hxx * view c A + view c X * heq

private theorem chain_adj {n : ℕ} {Γ : List (Fm PTm n)}
    {E e d qX qY qZ u X Y Z β W A A1 A2 A3 : PTm n}
    (c : Γ ⊢[PRAAx] RationalStarAlgebraTraceForm.isCommRatAlg E e d)
    (step1 : Γ ⊢[PRAAx] matEq (scaleMat (natCode qX) A d one) (algMul E d X A1) d one)
    (step2 : Γ ⊢[PRAAx] matEq (scaleMat (natCode qY) A1 d one) (algMul E d Y A2) d one)
    (step3 : Γ ⊢[PRAAx] matEq (scaleMat (natCode qZ) A2 d one) (algMul E d Z A3) d one)
    (hβ : Γ ⊢[PRAAx] matEq (algMul E d X Y) β d one)
    (hrel : Γ ⊢[PRAAx] matEq (algMul E d β Z) (scaleMat (natCode u) W d one) d one) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode (qX * qY * qZ)) A d one)
      (scaleMat (natCode u) (algMul E d W A3) d one) d one := by
  ipra_alg_expr c with [step1, step2, step3, hβ, hrel]
  rw [scalar_natCode_mul c (qX * qY) qZ, scalar_natCode_mul c qX qY]
  linear_combination (scalar c (natCode qY) * scalar c (natCode qZ)) * step1
    + scalar c (natCode qZ) * (view c X * step2)
    + (view c X * view c Y) * step3
    + hβ * (view c Z * view c A3)
    + hrel * view c A3

/-- Principal triple law: if `X * Y = β`, `t = r * s`, and `principalRelation E d β t Z h W u`,
then in the class group with modulus `k`, `[K(r, X)] · [K(s, Y)] · [K(h, Z)] = principal`. -/
theorem coprimeNormClass_principal_triple
    (ord : orderData E e d D ∈ theory M x)
    (p : ClassPresentations M x E e d D k)
    {t β : PTm 1}
    (ix : integerRect X d one ∈ theory M x) (okX : good r (norm E d X) ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) (okY : good s (norm E d Y) ∈ theory M x)
    (iz : integerRect Z d one ∈ theory M x) (okZ : good h (norm E d Z) ∈ theory M x)
    (ht : (r * s ≐ t) ∈ theory M x)
    (hβ : matEq (algMul E d X Y) β d one ∈ theory M x)
    (hpr : principalRelation E d β t Z h W u ∈ theory M x) :
    (classTimes E e d D k (classTimes E e d D k
        (coprimeNormClass E e d D r X) (coprimeNormClass E e d D s Y))
        (coprimeNormClass E e d D h Z) ≐
      classIndex E e d D (identityMat d)) ∈ theory M x := by
  let P : OrderProgram := ⟨E, e, d, D⟩
  let KX := coprimeNormKernel E e d r X
  let KY := coprimeNormKernel E e d s Y
  let KZ := coprimeNormKernel E e d h Z
  let KYZ := idealKernel E KZ d (unitInverse E e d Y) s
  let KXYZ := idealKernel E KYZ d (unitInverse E e d X) r
  let cX := coprimeNormClass E e d D r X
  let cY := coprimeNormClass E e d D s Y
  let cZ := coprimeNormClass E e d D h Z
  obtain ⟨hr, hqX, hneX, _⟩ := unpack_good okX
  obtain ⟨hs, hqY, hneY, _⟩ := unpack_good okY
  obtain ⟨hh, hqZ, hneZ, _⟩ := unpack_good okZ
  obtain ⟨ix', _, _, _⟩ := adjugate_factor ord ix okX
  obtain ⟨iy', _, _, _⟩ := adjugate_factor ord iy okY
  obtain ⟨iz', _, _, _⟩ := adjugate_factor ord iz okZ
  have hKX := coprimeNormKernel_full ord ix okX
  have hKY := coprimeNormKernel_full ord iy okY
  have hKZ := coprimeNormKernel_full ord iz okZ
  have hKYZ : fullIdeal E KYZ d ∈ theory M x :=
    ipra_fact [ord, hKZ, iy', hs] => kernel_full ord hKZ iy' hs
  have hKXYZ : fullIdeal E KXYZ d ∈ theory M x :=
    ipra_fact [ord, hKYZ, ix', hr] => kernel_full ord hKYZ ix' hr
  have hcX_on := coprimeNormClass_active ord ix okX
  have hcY_on := coprimeNormClass_active ord iy okY
  have hcZ_on := coprimeNormClass_active ord iz okZ
  have hunit_on : P.Active M x P.principal :=
    ipra_fact [ord] => (class_list ord (order_ideal ord)).andE₂.andE₁
  have hcX_addr : (cX ≐ kernelAddress E e d D (unitInverse E e d X) r P.principal) ∈ theory M x :=
    ipra_fact [ord, ix', hr] =>
      (kernel_on_class ord (order_ideal ord) ix' hr).eqSymm
  have hcY_addr : (cY ≐ kernelAddress E e d D (unitInverse E e d Y) s P.principal) ∈ theory M x :=
    ipra_fact [ord, iy', hs] =>
      (kernel_on_class ord (order_ideal ord) iy' hs).eqSymm
  have hYZ : (classTimes E e d D k cY cZ ≐ classIndex E e d D KYZ) ∈ theory M x := by
    have s1 := P.times_congr k hcY_addr (of_derivation .nil (.eqRefl cZ))
    have s2 := p.shift ord hunit_on hcZ_on iy' hs
    have s3' : (kernelAddress E e d D (unitInverse E e d Y) s (classTimes E e d D k P.principal cZ) ≐
        kernelAddress E e d D (unitInverse E e d Y) s cZ) ∈ theory M x := by
      have lu : (classTimes E e d D k P.principal cZ ≐ cZ) ∈ theory M x :=
        ipra_fact [a := p.comm ord hunit_on hcZ_on, b := p.unit ord hcZ_on] => a.eqTrans b
      exact ipra_fact [lu] =>
        kernelAddress_congr_arg (E := E) (e := e) (d := d) (D := D)
          (T := unitInverse E e d Y) (m := s) lu
    have s4 : (kernelAddress E e d D (unitInverse E e d Y) s cZ ≐ classIndex E e d D KYZ) ∈ theory M x :=
      ipra_fact [ord, hcZ_on, hKZ, iy', hs] =>
        (kernel_class ord ((class_entry ord hcZ_on).andE₂.andE₁) hKZ iy' hs
          (classIndex_fixed ord hKZ)).andE₁
    exact ipra_fact [s1, s2, s3', s4] => s1.eqTrans (s2.eqTrans (s3'.eqTrans s4))
  have hXYZ : (classTimes E e d D k (classTimes E e d D k cX cY) cZ ≐
      classIndex E e d D KXYZ) ∈ theory M x := by
    have ha := p.assoc ord hcX_on hcY_on hcZ_on
    have s0 := P.times_congr k (of_derivation .nil (.eqRefl cX)) hYZ
    have s1 := P.times_congr k hcX_addr (of_derivation .nil (.eqRefl (classIndex E e d D KYZ)))
    have hKYZ_on : P.Active M x (classIndex E e d D KYZ) :=
      ipra_fact [ord, hKYZ] => (class_list ord hKYZ).andE₂.andE₁
    have s2 := p.shift ord hunit_on hKYZ_on ix' hr
    have lu : (classTimes E e d D k P.principal (classIndex E e d D KYZ) ≐
        classIndex E e d D KYZ) ∈ theory M x :=
      ipra_fact [a := p.comm ord hunit_on hKYZ_on, b := p.unit ord hKYZ_on] => a.eqTrans b
    have s3 : (kernelAddress E e d D (unitInverse E e d X) r
        (classTimes E e d D k P.principal (classIndex E e d D KYZ)) ≐
        kernelAddress E e d D (unitInverse E e d X) r (classIndex E e d D KYZ)) ∈ theory M x :=
      ipra_fact [lu] =>
        kernelAddress_congr_arg (E := E) (e := e) (d := d) (D := D)
          (T := unitInverse E e d X) (m := r) lu
    have s4 : (kernelAddress E e d D (unitInverse E e d X) r (classIndex E e d D KYZ) ≐
        classIndex E e d D KXYZ) ∈ theory M x :=
      ipra_fact [ord, hKYZ_on, hKYZ, ix', hr] =>
        (kernel_class ord ((class_entry ord hKYZ_on).andE₂.andE₁) hKYZ ix' hr
          (classIndex_fixed ord hKYZ)).andE₁
    exact ipra_fact [ha, s0, s1, s2, s3, s4] =>
      ha.eqTrans (s0.eqTrans (s1.eqTrans (s2.eqTrans (s3.eqTrans s4))))
  have iw : integerRect W d one ∈ theory M x := ipra_fact [hpr] => hpr.andE₁
  have hnw : (norm E d W ≐ t * h) ∈ theory M x := ipra_fact [hpr] => hpr.andE₂.andE₁
  have hcop_u : (gcd u (t * h) ≐ one) ∈ theory M x :=
    ipra_fact [hpr] => hpr.andE₂.andE₂.andE₂.andE₁
  have hrel : matEq (algMul E d β Z) (scaleMat (natCode u) W d one) d one ∈ theory M x :=
    ipra_fact [hpr] => hpr.andE₂.andE₂.andE₂.andE₂
  have hth_eq : (r * s * h ≐ t * h) ∈ theory M x :=
    ipra_fact [ht] => congrMul ht (.eqRefl h)
  have hnw' : (norm E d W ≐ r * s * h) ∈ theory M x :=
    ipra_fact [hnw, hth_eq] => hnw.eqTrans hth_eq.eqSymm
  have hrsh : le one (r * s * h) ∈ theory M x :=
    ipra_fact [hr, hs, hh] => Common.one_le_mul _ _ (Common.one_le_mul _ _ hr hs) hh
  have okW : good (r * s * h) (norm E d W) ∈ theory M x :=
    ipra_fact [hrsh, hnw'] =>
      DiophantineNumberTheory.CoprimeFactor.good_of_split hrsh (le_refl one)
        (hnw'.eqTrans (Common.mul_one_right _).eqSymm) (coprime_one _)
  obtain ⟨iw', _, _, _⟩ := adjugate_factor ord iw okW
  let qX := quo (norm E d X) r
  let qY := quo (norm E d Y) s
  let qZ := quo (norm E d Z) h
  have hβZ : matEq (algMul E d (algMul E d X Y) Z) (algMul E d β Z) d one ∈ theory M x := by
    ipra_derive [ord, hβ]
    have c2 := ord.andE₁.andE₁
    ipra_alg_expr c2 with [hβ]
    linear_combination hβ * view c2 Z
  have hq_prod : (qX * qY * qZ ≐ pw u d) ∈ theory M x := by
    ipra_derive [ord, ix, iy, iz, iw, hβZ, hrel, hneX, hneY, hneZ, hnw', hrsh]
    have base := ord.andE₂.andE₁
    have c := ord.andE₁.andE₁.andE₁
    have h1 := norm_product c base (integer_product base ix iy) iz
    have h2 := congrMul (norm_product c base ix iy) (.eqRefl (norm E d Z))
    have h3 := (norm_congr E hβZ).eqTrans (norm_scale (c := u) base iw hrel)
    have hlhs : _ ⊢[PRAAx] norm E d X * norm E d Y * norm E d Z ≐
        (r * s * h) * (qX * qY * qZ) :=
      (congrMul (congrMul hneX hneY) hneZ).eqTrans (by ipra_ring)
    have hrhs : _ ⊢[PRAAx] norm E d X * norm E d Y * norm E d Z ≐
        (r * s * h) * pw u d :=
      (h2.eqTrans (h1.eqTrans h3)).eqTrans
        ((congrMul (.eqRefl (pw u d)) hnw').eqTrans (mul_comm _ _))
    exact Common.mul_cancel_eq (Common.pos_of_one_le hrsh) (hlhs.eqSymm.eqTrans hrhs)
  have hcop_q : (gcd (r * s * h) (qX * qY * qZ) ≐ one) ∈ theory M x :=
    ipra_fact [hcop_u, hth_eq, hq_prod] =>
      (Gcd.congrGcd hth_eq hq_prod).eqTrans
        (coprime_pow_right (Gcd.coprime_symm hcop_u) d)
  have hinc : ∀ {A}, InIdeal M x KXYZ d A →
      InIdeal M x (coprimeNormKernel E e d (r * s * h) W) d A := by
    intro A hA
    have s1 := ipra_fact [ord, hKYZ, ix', hr, ia := hA.integral, ma := hA.member] =>
      kernel_image ord hKYZ ix' hr ia ma
    let A1 := kernelValue E KYZ d (unitInverse E e d X) r A
    have s2 := ipra_fact [ord, hKZ, iy', hs, s1] =>
      kernel_image ord hKZ iy' hs s1.andE₂.andE₁ s1.andE₂.andE₂.andE₁
    let A2 := kernelValue E KZ d (unitInverse E e d Y) s A1
    have s3 := ipra_fact [ord, iz', hh, s2] =>
      kernel_image ord (order_ideal ord) iz' hh s2.andE₂.andE₁ s2.andE₂.andE₂.andE₁
    let A3 := kernelValue E (identityMat d) d (unitInverse E e d Z) h A2
    have hqA : matEq (scaleMat (natCode (qX * qY * qZ)) (algMul E d (unitInverse E e d W) A) d one)
        (scaleMat (natCode (r * s * h)) (scaleMat (natCode u) A3 d one) d one) d one
        ∈ theory M x := by
      ipra_derive [ord, ix, iy, iz, iw, hneX, hneY, hneZ, hnw', hr, hs, hh, hqX, hqY, hqZ,
        hβ, hrel, s1, s2, s3]
      have eq1 := s1.andE₂.andE₂.andE₂
      have eq2 := s2.andE₂.andE₂.andE₂
      have eq3 := s3.andE₂.andE₂.andE₂
      have c := ord.andE₁.andE₁
      have hnx :=
        le_congr (.eqRefl one) hneX.eqSymm (Common.one_le_mul _ _ hr hqX)
      have hny :=
        le_congr (.eqRefl one) hneY.eqSymm (Common.one_le_mul _ _ hs hqY)
      have hnz :=
        le_congr (.eqRefl one) hneZ.eqSymm (Common.one_le_mul _ _ hh hqZ)
      have hnwm :=
        le_congr (.eqRefl one) hnw'.eqSymm (Common.one_le_mul _ _ (Common.one_le_mul _ _ hr hs) hh)
      have hxx' := adj_mul_scale ord ix hnx hneX
      have hyy' := adj_mul_scale ord iy hny hneY
      have hzz' := adj_mul_scale ord iz hnz hneZ
      have hww' := matEq_trans (algMul_comm c (unitInverse E e d W) W)
        (matEq_trans (image_adjugate e (integer_regular ord.andE₂.andE₁ iw) hnwm)
          (nat_scale_congr e d one hnw'))
      have step1 := step_adj c hr hxx' eq1
      have step2 := step_adj c hs hyy' eq2
      have step3 := step_adj c hh hzz' eq3
      have hchain := chain_adj c step1 step2 step3 hβ hrel
      ipra_alg_expr c with [hchain, hww']
      linear_combination view c (unitInverse E e d W) * hchain
        + scalar c (natCode u) * (hww' * view c A3)
    have iw1 : integerRect (algMul E d (unitInverse E e d W) A) d one ∈ theory M x :=
      ipra_fact [ord, iw', ia := hA.integral] => integer_product ord.andE₂.andE₁ iw' ia
    have iv1 : integerRect (scaleMat (natCode u) A3 d one) d one ∈ theory M x :=
      ipra_fact [s3] => integer_scale u s3.andE₂.andE₁
    obtain ⟨U', iu', heq⟩ := dvd_alg_of_coprime_scale ord hrsh hcop_q iw1 iv1 hqA
    exact (coprimeNormKernel_mem_iff ord iw okW hA.integral).mpr ⟨U', iu', heq⟩
  have hKW := coprimeNormKernel_full ord iw okW
  have hwt_XYZ : (weight KXYZ d ≐ r * s * h) ∈ theory M x := by
    have w1 := coprimeNormKernel_weight ord iz okZ
    have d2 := coprimeNormKernel_degree_on ord hKZ iy okY
    have w2 : (weight KYZ d ≐ s * h) ∈ theory M x :=
      ipra_fact [ord, hKZ, iy', hs, w1, d2] =>
        (kernel_volume ord hKZ iy' hs).eqSymm.eqTrans
          ((congrMul w1 d2).eqTrans (mul_comm h s))
    have d3 := coprimeNormKernel_degree_on ord hKYZ ix okX
    exact ipra_fact [ord, hKYZ, ix', hr, w2, d3] =>
      (kernel_volume ord hKYZ ix' hr).eqSymm.eqTrans
        ((congrMul w2 d3).eqTrans (by ipra_ring))
  have hwt_eq : (weight KXYZ d ≐ weight (coprimeNormKernel E e d (r * s * h) W) d) ∈ theory M x :=
    ipra_fact [hwt_XYZ, wW := coprimeNormKernel_weight ord iw okW] => hwt_XYZ.eqTrans wW.eqSymm
  have hcol := columns_of_members ord hKXYZ hinc
  have heq_W : (classIndex E e d D KXYZ ≐ coprimeNormClass E e d D (r * s * h) W) ∈ theory M x :=
    class_of_inclusion (q := P) ord hKW hKXYZ hcol (ipra_fact [hwt_eq] => hwt_eq.eqSymm)
  have hprinc := coprimeNormClass_of_norm_eq ord iw hrsh hnw'
  exact ipra_fact [hXYZ, heq_W, hprinc] => hXYZ.eqTrans (heq_W.eqTrans hprinc)

/-- Concrete finite reader labeling each stored pair `(accepted, element)` by the `ClassImage`
label of its `coprimeNormClass`. -/
def ClassImage.pairReader (b : ClassImage) (C : PTm 1) : PTm 2 :=
  let up (t : PTm 1) := inst1 t (var 1)
  inst2 b.encoder
    (coprimeNormClass (up b.E) (up b.e) (up b.d) (up b.D)
      (accepted (up b.E) (up b.d) (up C) (var 0))
      (element (up b.E) (up b.e) (up b.d) (up C) (var 0)))
    (var 1)

theorem ClassImage.pairReader_at (b : ClassImage) (C a : PTm 1) :
    inst2 (b.pairReader C) a (var 0) =
      b.label (coprimeNormClass b.E b.e b.d b.D
        (accepted b.E b.d C a) (element b.E b.e b.d C a)) := by
  change Syn.subst ![a, var 0] (b.pairReader C) = _
  simp only [ClassImage.pairReader, subst_inst2, subst_coprimeNormClass, subst_accepted,
    subst_element, subst_inst1, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    inst1_var, ClassImage.encoder_at]

/-- Semantic pair-label relation associated with a `ClassImage` `b`. -/
def ClassImage.PairRelation (b : ClassImage) (M : PRAModel) (x : M.V)
    (r X i : PTm 1) : Prop :=
  integerRect X b.d one ∈ theory M x ∧
    good r (norm b.E b.d X) ∈ theory M x ∧
    (b.label (coprimeNormClass b.E b.e b.d b.D r X) ≐ i) ∈ theory M x

/-- Concrete `PairLabels` for any `ClassImage` `b` equipped with `ClassPresentations`,
`ProductCongruence`, and `ReductionAt`, using Wave 111's `b.completionOp k`. -/
theorem ClassImage.ProductCongruence.pairLabels {b : ClassImage} {C d₀ : PTm 1}
    (c : b.ProductCongruence M x k)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (p : ClassPresentations M x b.E b.e b.d b.D k)
    (red : ReductionAt M x b.E b.e b.d C d₀) :
    PairLabels M x b.E b.e b.d C (b.pairReader C) (b.completionOp k) (var 0)
      (b.PairRelation M x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a _
    obtain ⟨ix, gc⟩ := red.prepared a
    refine ⟨ix, ipra_fact [gc] => gc.andE₁, ?_⟩
    rw [b.pairReader_at]
    exact of_derivation .nil (.eqRefl _)
  · intro r s X Y i D₀ hs ix okX iy okY id0 hshift
    have heq := coprimeNormClass_transport ord hs ix okX iy okY id0 hshift
    have hl := b.label_congr heq
    constructor
    · rintro ⟨_, _, hi⟩
      exact ⟨iy, okY, ipra_fact [hl, hi] => hl.eqSymm.eqTrans hi⟩
    · rintro ⟨_, _, hi⟩
      exact ⟨ix, okX, ipra_fact [hl, hi] => hl.eqTrans hi⟩
  · intro r s X Y i j t β h Z l W u hX hY hZ ht hβ hpr
    obtain ⟨ix, okX, hi⟩ := hX
    obtain ⟨iy, okY, hj⟩ := hY
    obtain ⟨iz, okZ, hk⟩ := hZ
    have hcX := coprimeNormClass_active ord ix okX
    have hcY := coprimeNormClass_active ord iy okY
    have hcZ := coprimeNormClass_active ord iz okZ
    have hrel := coprimeNormClass_principal_triple ord p ix okX iy okY iz okZ ht hβ hpr
    have hcomp := c.completionOp_mul_inv ord p hcX hcY hcZ hrel
    exact ipra_fact [hk, hcomp, hi, hj] =>
      hk.eqSymm.eqTrans (hcomp.eqTrans (congrInst3 (b.completionOp k) hi hj (.eqRefl (var 0))))

/-- `b.pairReader C` evaluates to `0` at the stored unit address. -/
theorem ClassImage.pairReader_unit (b : ClassImage) {C d₀ : PTm 1}
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (red : ReductionAt M x b.E b.e b.d C d₀) :
    (inst2 (b.pairReader C) (store b.d C one b.e) (var 0) ≐ zero) ∈ theory M x := by
  rw [b.pairReader_at]
  have hsu : ((accepted b.E b.d C (store b.d C one b.e) ≐ one) ⋏
      matEq (element b.E b.e b.d C (store b.d C one b.e)) b.e b.d one) ∈ theory M x := by
    ipra_derive [hC := red.two_le]
    exact (RationalBoundedInputs.store_unit b.E b.e b.d (le_trans Common.one_le_two hC)).andE₂
  have hacc : (accepted b.E b.d C (store b.d C one b.e) ≐ one) ∈ theory M x :=
    ipra_fact [hsu] => hsu.andE₁
  have helm : matEq (element b.E b.e b.d C (store b.d C one b.e)) b.e b.d one ∈ theory M x :=
    ipra_fact [hsu] => hsu.andE₂
  have ie_el := (red.prepared (store b.d C one b.e)).1
  have hnm : (norm b.E b.d (element b.E b.e b.d C (store b.d C one b.e)) ≐ one) ∈ theory M x :=
    ipra_fact [ord, helm] =>
      (norm_congr b.E helm).eqTrans (norm_unit ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁
        ord.andE₂.andE₂.andE₁)
  have hcls : (coprimeNormClass b.E b.e b.d b.D
      (accepted b.E b.d C (store b.d C one b.e))
      (element b.E b.e b.d C (store b.d C one b.e)) ≐ b.principal) ∈ theory M x := by
    have h1 := coprimeNormClass_of_norm_eq ord ie_el (of_derivation .nil (le_refl one)) hnm
    have h0 : (coprimeNormClass b.E b.e b.d b.D
        (accepted b.E b.d C (store b.d C one b.e))
        (element b.E b.e b.d C (store b.d C one b.e)) ≐
        coprimeNormClass b.E b.e b.d b.D one
        (element b.E b.e b.d C (store b.d C one b.e))) ∈ theory M x :=
      ipra_fact [hacc] =>
        coprimeNormClass_congr_r (E := b.E) (e := b.e) (d := b.d) (D := b.D)
          (X := element b.E b.e b.d C (store b.d C one b.e)) hacc
    exact ipra_fact [h0, h1] => h0.eqTrans h1
  exact ipra_fact [hl := b.label_congr hcls, ord] =>
    hl.eqTrans (ClassImage.label_principal (b := b) ord)

/-- For any active class `a_tgt`, `ClassPresentations` at modulus `k ≥ 2` produces an integral
element `X₁` and positive norm factor `s₁` coprime to `k` with `coprimeNormClass s₁ X₁ = a_tgt`. -/
theorem ClassPresentations.represented_coprime {a_tgt : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (p : ClassPresentations M x E e d D k)
    (hk2 : le two k ∈ theory M x)
    (ha : (classBit E e d D a_tgt ≐ one) ∈ theory M x) :
    ∃ s₁ X₁, integerRect X₁ d one ∈ theory M x ∧
      good s₁ (norm E d X₁) ∈ theory M x ∧
      (gcd k s₁ ≐ one) ∈ theory M x ∧
      (coprimeNormClass E e d D s₁ X₁ ≐ a_tgt) ∈ theory M x := by
  let a_inv := classInverse E e d D k a_tgt
  have hinv : (classBit E e d D a_inv ≐ one) ∈ theory M x := p.classInverse_active ord ha
  have A_full : fullIdeal E (classBasis d D a_inv) d ∈ theory M x :=
    ipra_fact [ord, hinv] => (class_entry ord hinv).andE₂.andE₁
  let pres := p.read hinv
  let X₁ := presentationX E e d (classBasis d D a_inv) k
  let s₁ := classRelativeSize E e d D k a_inv
  let c₁ := classCofactor E e d D k a_inv
  have hnp := p.norm_pair ord hinv
  have hcop_k : (gcd k s₁ ≐ one) ∈ theory M x :=
    ipra_fact [h := hnp.2] => Gcd.coprime_divisors h (dvd_refl k) (dvd_of_multiple (mul_comm c₁ s₁))
  have hnm_eq : (norm E d X₁ ≐ s₁ * weight (classBasis d D a_inv) d) ∈ theory M x :=
    ipra_fact [ord, A_full, ix := pres.integral.1, mx := pres.member] =>
      (ideal_relative_exact ord A_full ix mx).eqSymm.eqTrans (mul_comm _ _)
  have hs₁_pos : le one s₁ ∈ theory M x := by
    ipra_derive [hk2, hcop_k]
    refine .orE (zero_or_succ s₁) ?_
      (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred s₁)))
    exact ((Gcd.zero_not_coprime hk2.wk).impE
      ((Gcd.gcd_comm zero k).eqTrans
        ((Gcd.congrGcd (.eqRefl k) Prf.hyp0.eqSymm).eqTrans hcop_k.wk))).botE _
  have hw_pos : le one (weight (classBasis d D a_inv) d) ∈ theory M x :=
    ipra_fact [A_full] => A_full.andE₂.andE₁
  have hcop_w : (gcd s₁ (weight (classBasis d D a_inv) d) ≐ one) ∈ theory M x := by
    have hwd : dvd (weight (classBasis d D a_inv) d) (pw k d) ∈ theory M x :=
      ipra_fact [ord, A_full, hm := p.modulus.contains hinv] =>
        ideal_weight_dvd_power ord A_full hm
    exact ipra_fact [hcop_k, hwd] =>
      Gcd.coprime_symm (Gcd.coprime_divisors (coprime_pow_left hcop_k d) hwd (dvd_refl s₁))
  have ok₁ : good s₁ (norm E d X₁) ∈ theory M x :=
    ipra_fact [hs₁_pos, hw_pos, hnm_eq, hcop_w] =>
      DiophantineNumberTheory.CoprimeFactor.good_of_split hs₁_pos hw_pos hnm_eq hcop_w
  have hcls : (coprimeNormClass E e d D s₁ X₁ ≐ a_tgt) ∈ theory M x := by
    have hc_on := coprimeNormClass_active ord pres.integral.1 ok₁
    have hrel : (classTimes E e d D k (coprimeNormClass E e d D s₁ X₁) a_inv ≐
        classIndex E e d D (identityMat d)) ∈ theory M x := by
      let P : OrderProgram := ⟨E, e, d, D⟩
      have hix' := (adjugate_factor ord pres.integral.1 ok₁).1
      have haddr : (coprimeNormClass E e d D s₁ X₁ ≐
          kernelAddress E e d D (unitInverse E e d X₁) s₁ P.principal) ∈ theory M x :=
        ipra_fact [ord, hix', hs₁_pos] =>
          (kernel_on_class ord (order_ideal ord) hix' hs₁_pos).eqSymm
      have hunit_on : P.Active M x P.principal :=
        ipra_fact [ord] => (class_list ord (order_ideal ord)).andE₂.andE₁
      have s1 := P.times_congr k haddr (of_derivation .nil (.eqRefl a_inv))
      have s2 := p.shift ord hunit_on hinv hix' hs₁_pos
      have lu : (classTimes E e d D k P.principal a_inv ≐ a_inv) ∈ theory M x :=
        ipra_fact [a := p.comm ord hunit_on hinv, b := p.unit ord hinv] => a.eqTrans b
      have s3 : (kernelAddress E e d D (unitInverse E e d X₁) s₁
          (classTimes E e d D k P.principal a_inv) ≐
          kernelAddress E e d D (unitInverse E e d X₁) s₁ a_inv) ∈ theory M x :=
        ipra_fact [lu] =>
          kernelAddress_congr_arg (E := E) (e := e) (d := d) (D := D)
            (T := unitInverse E e d X₁) (m := s₁) lu
      let KA := idealKernel E (classBasis d D a_inv) d (unitInverse E e d X₁) s₁
      have hKA : fullIdeal E KA d ∈ theory M x :=
        ipra_fact [ord, A_full, hix', hs₁_pos] => kernel_full ord A_full hix' hs₁_pos
      have hwt_KA : (weight KA d ≐ norm E d X₁) ∈ theory M x :=
        ipra_fact [ord, A_full, hix', hs₁_pos,
          d1 := coprimeNormKernel_degree_on ord A_full pres.integral.1 ok₁, hnm_eq] =>
          ((kernel_volume ord A_full hix' hs₁_pos).eqSymm.eqTrans
            ((congrMul (.eqRefl _) d1).eqTrans (mul_comm _ s₁))).eqTrans hnm_eq.eqSymm
      have hnm_pos : le one (norm E d X₁) ∈ theory M x :=
        ipra_fact [hs₁_pos, hw_pos, hnm_eq] =>
          le_congr (.eqRefl one) hnm_eq.eqSymm (Common.one_le_mul _ _ hs₁_pos hw_pos)
      have hK_cls : (classIndex E e d D KA ≐ P.principal) ∈ theory M x := by
        refine classIndex_principal_of_contains ord hKA pres.integral.1 hnm_pos
          (of_derivation .nil (.eqRefl _)) hwt_KA ?_
        intro V iv
        have iwv : integerRect (algMul E d X₁ V) d one ∈ theory M x :=
          ipra_fact [ord, ix := pres.integral.1, iv] => integer_product ord.andE₂.andE₁ ix iv
        have mwv : latticeMem (classBasis d D a_inv) d (algMul E d X₁ V) ∈ theory M x :=
          ipra_fact [ord, A_full, iv, ix := pres.integral.1, mx := pres.member] =>
            RationalCosetCode.latticeMem_congr A_full.andE₁ A_full.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
              (integer_product ord.andE₂.andE₁ iv ix) (integer_product ord.andE₂.andE₁ ix iv)
              (algMul_comm ord.andE₁.andE₁ V X₁) (ideal_left ord A_full iv ix mx)
        have mwV : latticeMem (classBasis d D a_inv) d
            (scaleMat (natCode (weight (classBasis d D a_inv) d)) V d one) ∈ theory M x :=
          ipra_fact [ord, A_full, iv] =>
            lattice_of_index_dvd A_full.andE₁ A_full.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
              iv (dvd_refl _)
        have heq_adj : matEq (algMul E d (unitInverse E e d X₁) (algMul E d X₁ V))
            (scaleMat (natCode s₁) (scaleMat (natCode (weight (classBasis d D a_inv) d)) V d one)
              d one) d one ∈ theory M x := by
          ipra_derive [ord, ix := pres.integral.1, hnm_pos, hnm_eq]
          have c := ord.andE₁.andE₁
          have hxx' := matEq_trans (algMul_comm c (unitInverse E e d X₁) X₁)
            (adj_mul_scale ord ix hnm_pos hnm_eq)
          ipra_alg_expr c with [hxx']
          rw [scalar_natCode_mul c s₁ (weight (classBasis d D a_inv) d)] at hxx'
          linear_combination hxx' * view c V
        refine ⟨iwv, ipra_fact [ord, A_full, hix', hs₁_pos, iwv, mwv, iv, mwV, heq_adj] =>
          kernel_member ord A_full hix' hs₁_pos iwv mwv
            (integer_scale (weight (classBasis d D a_inv) d) iv) mwV heq_adj⟩
      have hK_addr : (kernelAddress E e d D (unitInverse E e d X₁) s₁ a_inv ≐
          classIndex E e d D KA) ∈ theory M x :=
        of_derivation .nil (.eqRefl (classIndex E e d D KA))
      exact ipra_fact [s1, s2, s3, hK_addr, hK_cls] =>
        s1.eqTrans (s2.eqTrans (s3.eqTrans (hK_addr.eqTrans hK_cls)))
    have hinv_eq := p.eq_classInverse_of_times_eq_principal ord hinv hc_on
      (ipra_fact [hrel, c := p.comm ord hinv hc_on] => c.eqTrans hrel)
    have hinv2 := p.classInverse_involutive ord ha
    exact ipra_fact [hinv_eq, hinv2] => hinv_eq.eqTrans hinv2
  exact ⟨s₁, X₁, pres.integral.1, ok₁, hcop_k, hcls⟩

/-- Every label `i < b.card` is directly represented on `(b.E, b.e, b.d, b.D)` when `2 ≤ k`. -/
theorem ClassImage.ProductCongruence.represented_at {b : ClassImage} {i : PTm 1}
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (p : ClassPresentations M x b.E b.e b.d b.D k)
    (hk2 : le two k ∈ theory M x)
    (hi : lt i b.card ∈ theory M x) :
    represented M x b.E b.d (b.PairRelation M x) i := by
  have ds := ipra_fact [ord, hi] => ClassImage.decode_spec ord hi
  have hd : (classBit b.E b.e b.d b.D (b.decode i) ≐ one) ∈ theory M x :=
    ipra_fact [ds] => ds.andE₁
  have hl : (b.label (b.decode i) ≐ i) ∈ theory M x :=
    ipra_fact [ds] => ds.andE₂
  obtain ⟨s₁, X₁, ix₁, ok₁, _, hcls⟩ := p.represented_coprime ord hk2 hd
  exact ⟨s₁, X₁, ix₁, ok₁, ix₁, ok₁,
    ipra_fact [lc := b.label_congr hcls, hl] => lc.eqTrans hl⟩

end CoprimeNormKernelInvarianceAndPairLabels

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
