import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarFixed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeSeparation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrderProgram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImageIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderChange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelWitness
import IPRADerivations.Core.Gcd
import IPRADerivations.DiophantineNumberTheory.QuadraticSupplements
import IPRADerivations.Foundations.GeneratedModels.BoundedInjections

/-! # Overorder embedding and canonical `𝔽_m` residue evaluation for degree-1 prime kernels

1. **Section 1 (`embedOver`)**: Embeds any integral element `X` of `p : OrderProgram` into
   its enlarged order `p.enlarged` via `latticeCoords p.basis p.d (C · X)`, preserving
   the unit, addition, natural scaling, and algebra multiplication.
2. **Section 2 (`kernelEval`)**: For any degree-1 `PrimeKernel` over a prime `m`
   (`kernelDegree F (identityMat d) d T m = m`), constructs the primitive-recursive
   residue evaluation `kernelEval F u d T m X < m` using `BoundedInverse.boundedPreimage`
   and proves it is a unital ring homomorphism onto `ℤ/mℤ`.
3. **Section 3 (`rb_one_of_enlarged_square`)**: Turns any integral square root
   `X * X = d₀ · p.e` in `p` into a quadratic-residue witness `rb m d₀ ≐ one` at every
   degree-1 prime kernel of `p.enlarged` over a prime `m`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matNeg zeroMat matAdd_congr_matEq matAdd_zero_left matMul_zero_right)
open LeanProofs.IPRA.Analysis.RationalCosetCode
  (code code_lt collision latticeCoords latticeMem latticeMem_congr
   code_zero_of_product product_of_code_zero code_eq_of_difference subst_code subst_latticeCoords)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_refl)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect integer_add integer_neg integer_zero)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalKernelProduct (cancel_left)
open LeanProofs.IPRA.Analysis.RationalLevelBasis (cancel_scale)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_refl matEq_symm matEq_trans matMul
   matMul_congr_left matMul_congr_right matMul_id_left)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity (matMul_add_right scaleMat_add)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq scaleMat_one subst_scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matSub matSub_self matSub_eq_of_add matSub_congr_matEq matAdd_cancel_right matMul_sub_right)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_add nat_scale_congr nat_scale_mul)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul isRatAlg_leftUnit regRep regRep_scale regRep_congr_matEq)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.DiophantineNumberTheory.PairProduct (sqB sq_search_no_root)
open LeanProofs.IPRA.Foundations.BoundedInverse
  (boundedInto boundedInjective boundedPreimage bounded_injective_at bounded_preimage_spec)
open LeanProofs.IPRA.Foundations.GeneratedModels
  (theory of_derivation boundedInto_iff boundedInjective_iff mem_or_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Private algebraic helpers
-- ============================================================================

section Helpers

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem nat_scale_zero (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode zero) A M N) (zeroMat M N) M N :=
  matAdd_cancel_right (ipra_chain matEq_trans [
    nat_scale_add zero zero A M N,
    nat_scale_congr A M N (zero_add zero),
    matEq_symm (matAdd_zero_left (scaleMat (natCode zero) A M N) M N)])

private theorem nat_scale_one (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode one) A M N) A M N :=
  scaleMat_one A M N

private theorem code_congr_matEq {A d X Y : PTm n}
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d))
    (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (h : Γ ⊢[PRAAx] matEq X Y d one) :
    Γ ⊢[PRAAx] code A d X ≐ code A d Y :=
  code_eq_of_difference ia nz hd ix iy (integer_zero d one)
    (ipra_chain matEq_trans [
      matSub_congr_matEq h (matEq_refl Y d one),
      matSub_self Y d one,
      matEq_symm (matMul_zero_right d d one A)])

private theorem algMul_leftUnit {F u d X : PTm n}
    (hAlg : Γ ⊢[PRAAx] RationalStarAlgebraTraceForm.isRatAlg F u d) :
    Γ ⊢[PRAAx] matEq (algMul F d u X) X d one :=
  matEq_trans (matMul_congr_left X d d one (isRatAlg_leftUnit hAlg)) (matMul_id_left X d one)

private theorem algMul_rightUnit {F u d X : PTm n}
    (hComm : Γ ⊢[PRAAx] RationalStarAlgebraTraceForm.isCommRatAlg F u d) :
    Γ ⊢[PRAAx] matEq (algMul F d X u) X d one :=
  matEq_trans (algMul_comm hComm X u) (algMul_leftUnit hComm.andE₁)

private theorem algMul_natScalar_left {F u d a X : PTm n}
    (hAlg : Γ ⊢[PRAAx] RationalStarAlgebraTraceForm.isRatAlg F u d) :
    Γ ⊢[PRAAx] matEq (algMul F d (scaleMat (natCode a) u d one) X)
      (scaleMat (natCode a) X d one) d one :=
  ipra_chain matEq_trans [
    matMul_congr_left X d d one (regRep_scale (natCode a) F d u),
    scaleMat_mul_right (natCode a) (regRep F d u) X d d one,
    scaleMat_congr_matEq (rationalEq_refl _) (algMul_leftUnit hAlg)]

private theorem algMul_sub_right {F d A B C : PTm n} :
    Γ ⊢[PRAAx] matEq (algMul F d A (matSub B C d one))
      (matSub (algMul F d A B) (algMul F d A C) d one) d one :=
  matMul_sub_right (regRep F d A) B C d d one

private theorem matSub_add_matSub (P Q R M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matSub P Q M N) (matSub Q R M N) M N) (matSub P R M N) M N := by
  ipra_mat_expr

private theorem matSub_matAdd_pair (X Y A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matAdd X Y M N) (matAdd A B M N) M N)
      (matAdd (matSub X A M N) (matSub Y B M N) M N) M N := by
  ipra_mat_expr

private theorem add_monus_of_le_dk {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (add_comm a (monus b a)).eqTrans
    ((monus_max b a).eqTrans ((congrAdd h (.eqRefl b)).eqTrans (zero_add b)))

private theorem nat_scale_rem_congr {F u d D_F T m s : PTm n}
    (ord : Γ ⊢[PRAAx] orderData F u d D_F)
    (hm : Γ ⊢[PRAAx] prime m)
    (it : Γ ⊢[PRAAx] integerRect T d one) :
    Γ ⊢[PRAAx] code (idealKernel F (identityMat d) d T m) d (scaleMat (natCode s) u d one) ≐
      code (idealKernel F (identityMat d) d T m) d (scaleMat (natCode (rem s m)) u d one) := by
  have hm1 := le_of_lt hm.andE₁
  have a := order_ideal ord
  have hK := kernel_full ord a it hm1
  have ie := ord.andE₂.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have hq_mem : Γ ⊢[PRAAx] latticeMem (idealKernel F (identityMat d) d T m) d
      (scaleMat (natCode m) (scaleMat (natCode (quo s m)) u d one) d one) := by
    have iq := integer_scale (quo s m) ie
    have prod := integer_product ord.andE₂.andE₁ it iq
    have b := dilation_full ord a hm1
    have h1 : Γ ⊢[PRAAx] matEq
        (matMul (regRep F d T) (scaleMat (natCode m) (scaleMat (natCode (quo s m)) u d one) d one) d d one)
        (scaleMat (natCode m) (algMul F d T (scaleMat (natCode (quo s m)) u d one)) d one) d one :=
      scaleMat_mul_left (natCode m) (regRep F d T) (scaleMat (natCode (quo s m)) u d one) d d one
    have h2 : Γ ⊢[PRAAx] matEq
        (matMul (scaleMat (natCode m) (identityMat d) d d) (algMul F d T (scaleMat (natCode (quo s m)) u d one)) d d one)
        (scaleMat (natCode m) (algMul F d T (scaleMat (natCode (quo s m)) u d one)) d one) d one :=
      matEq_trans (scaleMat_mul_right (natCode m) (identityMat d) (algMul F d T (scaleMat (natCode (quo s m)) u d one)) d d one)
        (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left _ d one))
    have hit := code_zero_of_product b.andE₁ b.andE₂.andE₁ hd
      (integer_product ord.andE₂.andE₁ it (integer_scale m iq)) prod
      (matEq_trans h1 (matEq_symm h2))
    exact (order_kernel_iff ord hm1 it (integer_scale m iq)).iffMpr hit
  have hw := product_of_code_zero hK.andE₁ hK.andE₂.andE₁
    (integer_scale m (integer_scale (quo s m) ie)) hq_mem
  have hdm : Γ ⊢[PRAAx] s ≐ m * quo s m + rem s m := div_mod_eq s m
  have hsum : Γ ⊢[PRAAx] matEq (scaleMat (natCode s) u d one)
      (matAdd (scaleMat (natCode m) (scaleMat (natCode (quo s m)) u d one) d one)
        (scaleMat (natCode (rem s m)) u d one) d one) d one :=
    ipra_chain matEq_trans [
      nat_scale_congr u d one hdm,
      matEq_symm (nat_scale_add (m * quo s m) (rem s m) u d one),
      matAdd_congr_matEq (matEq_symm (nat_scale_mul m (quo s m) u d one)) (matEq_refl _ _ _)]
  have hsub := matEq_trans (matSub_eq_of_add hsum (matEq_refl _ _ _)) hw.andE₂
  exact code_eq_of_difference hK.andE₁ hK.andE₂.andE₁ hd
    (integer_scale s ie) (integer_scale (rem s m) ie) hw.andE₁ hsub

end Helpers

-- ============================================================================
-- Section 1: Overorder algebra homomorphism `embedOver : p → p.enlarged`
-- ============================================================================

section OverorderEmbed

variable {Γ : List (Fm PTm 1)} {p : OrderProgram} {X Y : PTm 1}

/-- Coordinates of `C · X` in the enlarged-order basis `p.basis` (`C := p.denom`). -/
def embedOver (p : OrderProgram) (X : PTm 1) : PTm 1 :=
  latticeCoords p.basis p.d (scaleMat (natCode p.denom) X p.d one)

/-- `embedOver` maps the identity of `p` identically to the identity of `p.enlarged`. -/
theorem embedOver_unit (p : OrderProgram) : embedOver p p.e = p.enlarged.e := rfl

private theorem basis_full (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D) :
    Γ ⊢[PRAAx] integerRect p.basis p.d p.d ⋏ le one (weight p.basis p.d) := by
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a, hc, _⟩
  exact stage_full ord a hc (le_refl p.d)

private theorem basis_closed (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D) :
    Γ ⊢[PRAAx] overClosed p.E p.basis p.d p.denom := by
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a, hc, unit⟩
  exact stabilizer_closure ord a hc unit

/-- `embedOver p X` is integral and satisfies `p.basis * embedOver p X = p.denom · X`. -/
theorem embedOver_spec (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (ix : Γ ⊢[PRAAx] integerRect X p.d one) :
    Γ ⊢[PRAAx] integerRect (embedOver p X) p.d one ⋏
      matEq (matMul p.basis (embedOver p X) p.d p.d one)
        (scaleMat (natCode p.denom) X p.d one) p.d one := by
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a, hc, _⟩
  have f := stage_full ord a hc (le_refl p.d)
  have h := product_of_code_zero f.andE₁ f.andE₂ (integer_scale p.denom ix)
    (stabilizer_contains ord a hc ix)
  exact .andI h.andE₁ (matEq_symm h.andE₂)

/-- `embedOver` preserves addition of integral elements. -/
theorem embedOver_add (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (ix : Γ ⊢[PRAAx] integerRect X p.d one) (iy : Γ ⊢[PRAAx] integerRect Y p.d one) :
    Γ ⊢[PRAAx] matEq (embedOver p (matAdd X Y p.d one))
      (matAdd (embedOver p X) (embedOver p Y) p.d one) p.d one := by
  have f := basis_full ord
  have sxy := embedOver_spec ord (integer_add ix iy)
  have sx := embedOver_spec ord ix
  have sy := embedOver_spec ord iy
  apply cancel_left f.andE₂
  exact ipra_chain matEq_trans [
    sxy.andE₂,
    scaleMat_add (natCode p.denom) X Y p.d one,
    matAdd_congr_matEq (matEq_symm sx.andE₂) (matEq_symm sy.andE₂),
    matEq_symm (matMul_add_right p.basis (embedOver p X) (embedOver p Y) p.d p.d one)]

/-- `embedOver` preserves natural scalar multiplication of integral elements. -/
theorem embedOver_scale (k : PTm 1) (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (ix : Γ ⊢[PRAAx] integerRect X p.d one) :
    Γ ⊢[PRAAx] matEq (embedOver p (scaleMat (natCode k) X p.d one))
      (scaleMat (natCode k) (embedOver p X) p.d one) p.d one := by
  have f := basis_full ord
  have sk := embedOver_spec ord (integer_scale k ix)
  have sx := embedOver_spec ord ix
  apply cancel_left f.andE₂
  exact ipra_chain matEq_trans [
    sk.andE₂,
    nat_scale_mul p.denom k X p.d one,
    nat_scale_congr X p.d one (mul_comm p.denom k),
    matEq_symm (nat_scale_mul k p.denom X p.d one),
    scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm sx.andE₂),
    matEq_symm (scaleMat_mul_left (natCode k) p.basis (embedOver p X) p.d p.d one)]

/-- `embedOver` preserves multiplication of integral elements into `p.enlarged.E`. -/
theorem embedOver_mul (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (ix : Γ ⊢[PRAAx] integerRect X p.d one) (iy : Γ ⊢[PRAAx] integerRect Y p.d one) :
    Γ ⊢[PRAAx] matEq (embedOver p (algMul p.E p.d X Y))
      (algMul p.enlarged.E p.d (embedOver p X) (embedOver p Y)) p.d one := by
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a, hc, unit⟩
  have f := stage_full ord a hc (le_refl p.d)
  have closed := stabilizer_closure ord a hc unit
  have sx := embedOver_spec ord ix
  have sy := embedOver_spec ord iy
  have sp := embedOver_spec ord (integer_product ord.andE₂.andE₁ ix iy)
  have op := over_product (embedOver p X) (embedOver p Y) ord f.andE₁ f.andE₂ hc closed
  have hL : Γ ⊢[PRAAx] matEq
      (algMul p.E p.d (scaleMat (natCode p.denom) X p.d one) (scaleMat (natCode p.denom) Y p.d one))
      (scaleMat (natCode p.denom) (scaleMat (natCode p.denom) (algMul p.E p.d X Y) p.d one) p.d one) p.d one :=
    ipra_chain matEq_trans [
      matMul_congr_left (scaleMat (natCode p.denom) Y p.d one) p.d p.d one
        (regRep_scale (natCode p.denom) p.E p.d X),
      scaleMat_mul_right (natCode p.denom) (regRep p.E p.d X)
        (scaleMat (natCode p.denom) Y p.d one) p.d p.d one,
      scaleMat_congr_matEq (rationalEq_refl _)
        (scaleMat_mul_left (natCode p.denom) (regRep p.E p.d X) Y p.d p.d one)]
  apply cancel_left f.andE₂
  apply cancel_scale hc
  exact ipra_chain matEq_trans [
    scaleMat_congr_matEq (rationalEq_refl _) sp.andE₂,
    matEq_symm hL,
    matMul_congr_left (scaleMat (natCode p.denom) Y p.d one) p.d p.d one
      (regRep_congr_matEq (E := p.E) (matEq_symm sx.andE₂)),
    matMul_congr_right (regRep p.E p.d (matMul p.basis (embedOver p X) p.d p.d one)) p.d p.d one
      (matEq_symm sy.andE₂),
    matEq_symm op]

end OverorderEmbed

-- ============================================================================
-- Section 2: Canonical `𝔽_m` residue evaluation on degree-1 prime kernels
-- ============================================================================

section KernelEval

variable {D : PRAModel} {x : D.V} {F u d D_F T m X Y : PTm 1}

/-- The index (lattice weight) of a degree-1 kernel equals `m`. -/
theorem degreeOne_kernel_weight
    (ord : orderData F u d D_F ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (it : integerRect T d one ∈ theory D x)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory D x) :
    (weight (idealKernel F (identityMat d) d T m) d ≐ m) ∈ theory D x := by
  ipra_derive [ord, hm, it, hdeg]
  exact (order_kernel_weight ord it (le_of_lt hm.andE₁)).eqTrans hdeg

/-- Every `m`-multiple of an integral column lies in the kernel `idealKernel F (identityMat d) d T m`. -/
theorem degreeOne_kernel_scale_mem
    (ord : orderData F u d D_F ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (it : integerRect T d one ∈ theory D x)
    (ix : integerRect X d one ∈ theory D x) :
    latticeMem (idealKernel F (identityMat d) d T m) d (scaleMat (natCode m) X d one) ∈ theory D x := by
  ipra_derive [ord, hm, it, ix]
  have hm1 := le_of_lt hm.andE₁
  have a := order_ideal ord
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have prod := integer_product ord.andE₂.andE₁ it ix
  have b := dilation_full ord a hm1
  let Δ := [orderData F u d D_F, prime m, integerRect T d one, integerRect X d one]
  have h1 := scaleMat_mul_left (Γ := Δ) (natCode m) (regRep F d T) X d d one
  have h2 := matEq_trans
    (scaleMat_mul_right (Γ := Δ) (natCode m) (identityMat d) (algMul F d T X) d d one)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left (algMul F d T X) d one))
  have hit := code_zero_of_product b.andE₁ b.andE₂.andE₁ hd
    (integer_product ord.andE₂.andE₁ it (integer_scale m ix)) prod
    (matEq_trans h1 (matEq_symm h2))
  exact (order_kernel_iff ord hm1 it (integer_scale m ix)).iffMpr hit

/-- No nonzero scalar `δ · u` with `1 ≤ δ < m` lies in a proper `PrimeKernel` over prime `m`. -/
theorem degreeOne_scalar_not_mem
    (ord : orderData F u d D_F ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x F d m T)
    {δ : PTm 1} (h1 : le one δ ∈ theory D x) (hlt : lt δ m ∈ theory D x) :
    latticeMem (idealKernel F (identityMat d) d T m) d (scaleMat (natCode δ) u d one) ∉ theory D x := by
  intro hmem
  apply k.proper ord (by ipra_derive [hm]; exact le_of_lt hm.andE₁)
  ipra_derive [ord, hm, it := k.integral, h1, hlt, hmem]
  let Δ : List (Fm PTm 1) := [
    orderData F u d D_F, prime m, integerRect T d one, le one δ, lt δ m,
    latticeMem (idealKernel F (identityMat d) d T m) d (scaleMat (natCode δ) u d one)]
  have hm1 := le_of_lt hm.andE₁
  have hcop : Δ ⊢[PRAAx] gcd δ m ≐ one := by
    let g := gcd δ m
    have hg1 : Δ ⊢[PRAAx] dvd g δ := (Gcd.gcd_dvd_all δ m).andE₁
    have hg2 : Δ ⊢[PRAAx] dvd g m := (Gcd.gcd_dvd_all δ m).andE₂
    refine .orE (zero_or_succ g) ?_ ?_
    · have hd0 : ((g ≐ zero) :: Δ) ⊢[PRAAx] m ≐ zero :=
        (Division.rem_by_zero m).eqSymm.eqTrans
          ((congrAp2 remF (.eqRefl m) Prf.hyp0.eqSymm).eqTrans hg2.wk)
      exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hd0 hm.wk.andE₁) (zero_le _)))
    · refine .orE (zero_or_succ (pred g)) ?_ ?_
      · exact Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
      · let Δ' := (pred g ≐ succ (pred (pred g))) :: (g ≐ succ (pred g)) :: Δ
        have h2g : Δ' ⊢[PRAAx] le two g :=
          le_congr (.eqRefl two) (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)).eqSymm
            ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
        have hgm : Δ' ⊢[PRAAx] g ≐ m := prime_eq_of_dvd hm.wk.wk h2g hg2.wk.wk
        have hle_mδ : Δ' ⊢[PRAAx] le m δ :=
          dvd_le_of_pos ((congrAp2 remF (.eqRefl δ) hgm.eqSymm).eqTrans hg1.wk.wk)
            (Common.pos_of_one_le h1.wk.wk)
        exact lt_irrefl m _ (lt_of_le_of_lt hle_mδ hlt.wk.wk)
  have sep := coprime_separation ord it it hm.andE₁ hcop
  unfold separates at sep
  ipra_rcases sep as ⟨iu, iv, ir, iw, split, tu, sv⟩
  have o := order_ideal ord
  have ka := kernel_full ord o it hm1
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  let A := scaleMat (natCode (AnalyticNumberTheory.ModularArithmetic.inverseResidue δ m)) u d one
  have ia := integer_scale (AnalyticNumberTheory.ModularArithmetic.inverseResidue δ m) ie
  have hmul := matEq_trans (scaleMat_mul_left (natCode δ) (regRep F d A) u d d one)
    (scaleMat_congr_matEq (rationalEq_refl _) (algMul_rightUnit ord.andE₁.andE₁))
  have hU_mem := latticeMem_congr ka.andE₁ ka.andE₂.andE₁ hd
    (integer_product base ia (integer_scale δ ie)) (integer_scale δ ia) hmul
    (ideal_left ord ka ia (integer_scale δ ie) hmem)
  let B := matNeg
    (scaleMat (natCode (quo (δ * AnalyticNumberTheory.ModularArithmetic.inverseResidue δ m) m)) u d one) d one
  have ib := integer_neg (integer_scale (quo (δ * AnalyticNumberTheory.ModularArithmetic.inverseResidue δ m) m) ie)
  have hkm := kernel_multiple ord o it hm1 (integer_scale m ib) iw sv ie (order_member ord ie)
  have hV_mem := latticeMem_congr ka.andE₁ ka.andE₂.andE₁ hd
    (integer_product base (integer_scale m ib) ie) (integer_scale m ib)
    (algMul_rightUnit ord.andE₁.andE₁) hkm
  exact latticeMem_congr ka.andE₁ ka.andE₂.andE₁ hd (integer_add iu iv) ie split
    (ideal_add ka.andE₁ ka.andE₂.andE₁ hd iu hU_mem iv hV_mem)

/-- Binary map sending `i` (with parameter `pairT K (pairT d u)`) to `code K d (i · u)`. -/
def scalarCodeMap : PTm 2 :=
  let K := fstT (var 1)
  let d := fstT (sndT (var 1))
  let u := sndT (sndT (var 1))
  code K d (scaleMat (natCode (var 0)) u d one)

private theorem scalarCodeMap_at {Γ : List (Fm PTm 1)} (K d u i : PTm 1) :
    Γ ⊢[PRAAx] inst2 scalarCodeMap i (pairT K (pairT d u)) ≐
      code K d (scaleMat (natCode i) u d one) := by
  ipra_eval [scalarCodeMap, subst_code, subst_scaleMat, subst_natCode]

/-- Primitive-recursive `𝔽_m` residue evaluation of an integral column `X` at a degree-1
kernel `idealKernel F (identityMat d) d T m`. -/
def kernelEval (F u d T m X : PTm 1) : PTm 1 :=
  let K := idealKernel F (identityMat d) d T m
  boundedPreimage scalarCodeMap m (pairT K (pairT d u)) (code K d X)

private theorem scalarCodeMap_range_and_inj
    (ord : orderData F u d D_F ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x F d m T)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory D x) :
    let K := idealKernel F (identityMat d) d T m
    boundedInto scalarCodeMap m m (pairT K (pairT d u)) ∈ theory D x ∧
    boundedInjective scalarCodeMap m (pairT K (pairT d u)) ∈ theory D x := by
  intro K
  have hw := degreeOne_kernel_weight ord hm k.integral hdeg
  have hK : fullIdeal F K d ∈ theory D x := by
    ipra_derive [ord, hm, it := k.integral]
    exact kernel_full ord (order_ideal ord) it (le_of_lt hm.andE₁)
  have hrange : boundedInto scalarCodeMap m m (pairT K (pairT d u)) ∈ theory D x := by
    refine boundedInto_iff.mpr fun i _ => ?_
    ipra_derive [ord, hK, hw]
    exact lt_congr (scalarCodeMap_at K d u i).eqSymm hw
      (code_lt hK.andE₁ hK.andE₂.andE₁ (integer_scale i ord.andE₂.andE₂.andE₁))
  have hinj : boundedInjective scalarCodeMap m (pairT K (pairT d u)) ∈ theory D x := by
    refine boundedInjective_iff.mpr fun i j hi hj heq => ?_
    have heq' : (code K d (scaleMat (natCode i) u d one) ≐
        code K d (scaleMat (natCode j) u d one)) ∈ theory D x := by
      ipra_derive [heq]
      exact (scalarCodeMap_at K d u i).eqSymm.eqTrans (heq.eqTrans (scalarCodeMap_at K d u j))
    have diff_not : ∀ a b : PTm 1, lt a b ∈ theory D x → lt b m ∈ theory D x →
        (code K d (scaleMat (natCode b) u d one) ≐
          code K d (scaleMat (natCode a) u d one)) ∈ theory D x → False := by
      intro a b hab hbm hcb
      let δ := monus b a
      have h1 : le one δ ∈ theory D x := by
        ipra_derive [hab]
        let Δ := [lt a b]
        have hba : Δ ⊢[PRAAx] a + δ ≐ b := add_monus_of_le_dk (le_of_lt hab)
        refine .orE (zero_or_succ δ) ?_ ?_
        · have hb_eq : ((δ ≐ zero) :: Δ) ⊢[PRAAx] b ≐ a :=
            hba.wk.eqSymm.eqTrans ((congrAdd (.eqRefl a) Prf.hyp0).eqTrans (add_zero a))
          exact .botE _ (lt_irrefl a _ (lt_congr (.eqRefl a) hb_eq hab.wk))
        · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm
            ((succ_monus_succ _ _).eqTrans (zero_le _))
      have hlt : lt δ m ∈ theory D x := by
        ipra_derive [hbm]
        exact lt_of_le_of_lt (Common.monus_le_self b a) hbm
      have hmem : latticeMem K d (scaleMat (natCode δ) u d one) ∈ theory D x := by
        ipra_derive [ord, hK, hab, hcb]
        have ie := ord.andE₂.andE₂.andE₁
        have hd := ord.andE₂.andE₂.andE₂.andE₂
        have hc := collision hK.andE₁ hK.andE₂.andE₁ (integer_scale b ie) (integer_scale a ie) hcb
        have hba := (add_monus_of_le_dk (le_of_lt hab)).eqSymm.eqTrans (add_comm a δ)
        have hsum := matEq_trans (nat_scale_congr u d one hba)
          (matEq_symm (nat_scale_add δ a u d one))
        exact code_zero_of_product hK.andE₁ hK.andE₂.andE₁ hd (integer_scale δ ie) hc.andE₁
          (matEq_trans (matEq_symm (matSub_eq_of_add hsum (matEq_refl _ _ _))) hc.andE₂)
      exact degreeOne_scalar_not_mem ord hm k h1 hlt hmem
    rcases mem_or_iff.mp (of_derivation .nil (lt_or_le i j)) with hij | hji_le
    · exact False.elim (diff_not i j hij hj (by ipra_derive [heq']; exact heq'.eqSymm))
    · rcases mem_or_iff.mp (of_derivation .nil (lt_or_le j i)) with hji | hij_le
      · exact False.elim (diff_not j i hji hi heq')
      · ipra_derive [hij_le, hji_le]
        exact le_antisymm hij_le hji_le
  exact ⟨hrange, hinj⟩

/-- Specification of `kernelEval`: returns `r < m` with `code K d X = code K d (r · u)`. -/
theorem kernelEval_spec
    (ord : orderData F u d D_F ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x F d m T)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory D x)
    (ix : integerRect X d one ∈ theory D x) :
    let K := idealKernel F (identityMat d) d T m
    let r := kernelEval F u d T m X
    lt r m ∈ theory D x ∧
    (code K d X ≐ code K d (scaleMat (natCode r) u d one)) ∈ theory D x := by
  intro K r
  obtain ⟨hrange, hinj⟩ := scalarCodeMap_range_and_inj ord hm k hdeg
  have hw := degreeOne_kernel_weight ord hm k.integral hdeg
  have hK : fullIdeal F K d ∈ theory D x := by
    ipra_derive [ord, hm, it := k.integral]
    exact kernel_full ord (order_ideal ord) it (le_of_lt hm.andE₁)
  have hcv : lt (code K d X) m ∈ theory D x := by
    ipra_derive [hK, hw, ix]
    exact lt_congr (.eqRefl _) hw (code_lt hK.andE₁ hK.andE₂.andE₁ ix)
  have hpre : (lt r m ⋏ (inst2 scalarCodeMap r (pairT K (pairT d u)) ≐ code K d X)) ∈ theory D x := by
    ipra_derive [hrange, hinj, hcv]
    exact bounded_preimage_spec scalarCodeMap m (pairT K (pairT d u)) (code K d X) hrange hinj hcv
  refine ⟨?_, ?_⟩
  · ipra_derive [hpre]; exact hpre.andE₁
  · ipra_derive [hpre]; exact hpre.andE₂.eqSymm.eqTrans (scalarCodeMap_at K d u r)

/-- Uniqueness: if `code K d X = code K d (s · u)`, then `kernelEval X = rem s m`. -/
theorem kernelEval_eq_rem_of_code
    (ord : orderData F u d D_F ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x F d m T)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory D x)
    (ix : integerRect X d one ∈ theory D x) {s : PTm 1}
    (hcode : (code (idealKernel F (identityMat d) d T m) d X ≐
        code (idealKernel F (identityMat d) d T m) d (scaleMat (natCode s) u d one)) ∈ theory D x) :
    (kernelEval F u d T m X ≐ rem s m) ∈ theory D x := by
  let K := idealKernel F (identityMat d) d T m
  let r := kernelEval F u d T m X
  obtain ⟨_, hinj⟩ := scalarCodeMap_range_and_inj ord hm k hdeg
  obtain ⟨hr_lt, hr_code⟩ := kernelEval_spec ord hm k hdeg ix
  ipra_derive [ord, hm, it := k.integral, hinj, hr_lt, hr_code, hcode]
  have hrem_lt := (div_mod_at (x := s) (Common.pos_of_one_le (le_of_lt hm.andE₁))).andE₂
  have hmap_eq := (scalarCodeMap_at K d u r).eqTrans
    (hr_code.eqSymm.eqTrans
      (hcode.eqTrans
        ((nat_scale_rem_congr ord hm it (s := s)).eqTrans (scalarCodeMap_at K d u (rem s m)).eqSymm)))
  exact bounded_injective_at scalarCodeMap m (pairT K (pairT d u)) r (rem s m) hinj hr_lt hrem_lt hmap_eq

/-- `kernelEval` sends a natural scalar `a · u` to `rem a m`. -/
theorem kernelEval_natScalar (a : PTm 1)
    (ord : orderData F u d D_F ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x F d m T)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory D x) :
    (kernelEval F u d T m (scaleMat (natCode a) u d one) ≐ rem a m) ∈ theory D x :=
  kernelEval_eq_rem_of_code ord hm k hdeg
    (by ipra_derive [ord]; exact integer_scale a ord.andE₂.andE₂.andE₁)
    (of_derivation .nil (.eqRefl _))

/-- `kernelEval` sends the zero column to `0`. -/
theorem kernelEval_zero
    (ord : orderData F u d D_F ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x F d m T)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory D x) :
    (kernelEval F u d T m (zeroMat d one) ≐ zero) ∈ theory D x := by
  have h := kernelEval_eq_rem_of_code ord hm k hdeg
    (of_derivation .nil (integer_zero d one))
    (s := zero)
    (by
      ipra_derive [ord, hm, it := k.integral]
      have hK := kernel_full ord (order_ideal ord) it (le_of_lt hm.andE₁)
      exact code_congr_matEq hK.andE₁ hK.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
        (integer_zero d one) (integer_scale zero ord.andE₂.andE₂.andE₁)
        (matEq_symm (nat_scale_zero u d one)))
  ipra_derive [h]
  exact h.eqTrans (rem_zero m)

/-- `kernelEval` sends the algebra identity `u` to `1`. -/
theorem kernelEval_unit
    (ord : orderData F u d D_F ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x F d m T)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory D x) :
    (kernelEval F u d T m u ≐ one) ∈ theory D x := by
  have h := kernelEval_eq_rem_of_code ord hm k hdeg
    (by ipra_derive [ord]; exact ord.andE₂.andE₂.andE₁)
    (s := one)
    (by
      ipra_derive [ord, hm, it := k.integral]
      have hK := kernel_full ord (order_ideal ord) it (le_of_lt hm.andE₁)
      exact code_congr_matEq hK.andE₁ hK.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
        ord.andE₂.andE₂.andE₁ (integer_scale one ord.andE₂.andE₂.andE₁)
        (matEq_symm (nat_scale_one u d one)))
  ipra_derive [hm, h]
  exact h.eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le (le_of_lt hm.andE₁)) hm.andE₁).andE₂

/-- `kernelEval` preserves addition modulo `m`. -/
theorem kernelEval_add
    (ord : orderData F u d D_F ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x F d m T)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory D x)
    (ix : integerRect X d one ∈ theory D x) (iy : integerRect Y d one ∈ theory D x) :
    (kernelEval F u d T m (matAdd X Y d one) ≐
      rem (kernelEval F u d T m X + kernelEval F u d T m Y) m) ∈ theory D x := by
  let K := idealKernel F (identityMat d) d T m
  let rX := kernelEval F u d T m X
  let rY := kernelEval F u d T m Y
  obtain ⟨_, hcX⟩ := kernelEval_spec ord hm k hdeg ix
  obtain ⟨_, hcY⟩ := kernelEval_spec ord hm k hdeg iy
  refine kernelEval_eq_rem_of_code ord hm k hdeg
    (by ipra_derive [ix, iy]; exact integer_add ix iy) (s := rX + rY) ?_
  ipra_derive [ord, hm, it := k.integral, ix, iy, hcX, hcY]
  have hK := kernel_full ord (order_ideal ord) it (le_of_lt hm.andE₁)
  have ie := ord.andE₂.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have cX := collision hK.andE₁ hK.andE₂.andE₁ ix (integer_scale rX ie) hcX
  have cY := collision hK.andE₁ hK.andE₂.andE₁ iy (integer_scale rY ie) hcY
  have hsub := ipra_chain matEq_trans [
    matSub_congr_matEq (matEq_refl _ _ _) (matEq_symm (nat_scale_add rX rY u d one)),
    matSub_matAdd_pair X Y (scaleMat (natCode rX) u d one) (scaleMat (natCode rY) u d one) d one,
    matAdd_congr_matEq cX.andE₂ cY.andE₂,
    matEq_symm (matMul_add_right K _ _ d d one)]
  exact code_eq_of_difference hK.andE₁ hK.andE₂.andE₁ hd
    (integer_add ix iy) (integer_scale (rX + rY) ie) (integer_add cX.andE₁ cY.andE₁) hsub

/-- `kernelEval` preserves multiplication modulo `m`. -/
theorem kernelEval_mul
    (ord : orderData F u d D_F ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x F d m T)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory D x)
    (ix : integerRect X d one ∈ theory D x) (iy : integerRect Y d one ∈ theory D x) :
    (kernelEval F u d T m (algMul F d X Y) ≐
      rem (kernelEval F u d T m X * kernelEval F u d T m Y) m) ∈ theory D x := by
  let K := idealKernel F (identityMat d) d T m
  let rX := kernelEval F u d T m X
  let rY := kernelEval F u d T m Y
  obtain ⟨_, hcX⟩ := kernelEval_spec ord hm k hdeg ix
  obtain ⟨_, hcY⟩ := kernelEval_spec ord hm k hdeg iy
  refine kernelEval_eq_rem_of_code ord hm k hdeg
    (by ipra_derive [ord, ix, iy]; exact integer_product ord.andE₂.andE₁ ix iy) (s := rX * rY) ?_
  ipra_derive [ord, hm, it := k.integral, ix, iy, hcX, hcY]
  have hK := kernel_full ord (order_ideal ord) it (le_of_lt hm.andE₁)
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have hComm := ord.andE₁.andE₁
  have hAlg := hComm.andE₁
  have sX := integer_scale rX ie
  have sY := integer_scale rY ie
  let dX := matSub X (scaleMat (natCode rX) u d one) d one
  let dY := matSub Y (scaleMat (natCode rY) u d one) d one
  have cX := collision hK.andE₁ hK.andE₂.andE₁ ix sX hcX
  have cY := collision hK.andE₁ hK.andE₂.andE₁ iy sY hcY
  have idX := integer_add ix (integer_neg sX)
  have idY := integer_add iy (integer_neg sY)
  have mX := code_zero_of_product hK.andE₁ hK.andE₂.andE₁ hd idX cX.andE₁ cX.andE₂
  have mY := code_zero_of_product hK.andE₁ hK.andE₂.andE₁ hd idY cY.andE₁ cY.andE₂
  have m1 := ideal_left ord hK iy idX mX
  have m2 := ideal_left ord hK sX idY mY
  have msum := ideal_add hK.andE₁ hK.andE₂.andE₁ hd
    (integer_product base iy idX) m1 (integer_product base sX idY) m2
  have wsum := product_of_code_zero hK.andE₁ hK.andE₂.andE₁
    (integer_add (integer_product base iy idX) (integer_product base sX idY)) msum
  have hmid := matEq_trans (algMul_natScalar_left hAlg) (nat_scale_mul rX rY u d one)
  have ht1 := ipra_chain matEq_trans [
    algMul_sub_right (F := F) (d := d) (A := Y) (B := X) (C := scaleMat (natCode rX) u d one),
    matSub_congr_matEq (algMul_comm hComm Y X) (algMul_comm hComm Y (scaleMat (natCode rX) u d one))]
  have ht2 := matEq_trans
    (algMul_sub_right (F := F) (d := d) (A := scaleMat (natCode rX) u d one)
      (B := Y) (C := scaleMat (natCode rY) u d one))
    (matSub_congr_matEq (matEq_refl _ _ _) hmid)
  have hsub := ipra_chain matEq_trans [
    matEq_symm (matSub_add_matSub (algMul F d X Y)
      (algMul F d (scaleMat (natCode rX) u d one) Y) (scaleMat (natCode (rX * rY)) u d one) d one),
    matAdd_congr_matEq (matEq_symm ht1) (matEq_symm ht2),
    wsum.andE₂]
  exact code_eq_of_difference hK.andE₁ hK.andE₂.andE₁ hd
    (integer_product base ix iy) (integer_scale (rX * rY) ie) wsum.andE₁ hsub

end KernelEval

-- ============================================================================
-- Section 3: Quadratic square-root Frobenius splitting
-- ============================================================================

section QuadraticSplitting

variable {D : PRAModel} {x : D.V} {X T m : PTm 1}

/-- If `X` is an integral element of `p` with `X * X = d₀ · p.e`, then at every
degree-1 prime kernel of `p.enlarged` over a prime `m`, `d₀` is a quadratic
residue modulo `m` (`rb m d₀ = 1`). -/
theorem rb_one_of_enlarged_square (p : OrderProgram) {d₀ : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (ix : integerRect X p.d one ∈ theory D x)
    (hsq : matEq (algMul p.E p.d X X) (scaleMat (natCode d₀) p.e p.d one) p.d one ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory D x) :
    (rb m d₀ ≐ one) ∈ theory D x := by
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory D x := by
    ipra_derive [ord]
    exact OrderProgram.enlarged_data (p := p) ord
  have iXe : integerRect (embedOver p X) p.d one ∈ theory D x := by
    ipra_derive [ord, ix]
    exact (embedOver_spec ord ix).andE₁
  let r := kernelEval p.enlarged.E p.enlarged.e p.d T m (embedOver p X)
  have hlt := (kernelEval_spec ordE hm k hdeg iXe).1
  have hmul := kernelEval_mul ordE hm k hdeg iXe iXe
  have hemb_sq : matEq (algMul p.enlarged.E p.d (embedOver p X) (embedOver p X))
      (scaleMat (natCode d₀) p.enlarged.e p.d one) p.d one ∈ theory D x := by
    ipra_derive [ord, ix, hsq]
    have h1 := matEq_symm (embedOver_mul ord ix ix)
    have h2 := embedOver_spec ord (integer_product ord.andE₂.andE₁ ix ix)
    have h3 := embedOver_scale d₀ ord ord.andE₂.andE₂.andE₁
    have h4 := embedOver_spec ord (integer_scale d₀ ord.andE₂.andE₂.andE₁)
    have f := basis_full ord
    have hprod_eq := cancel_left f.andE₂ (ipra_chain matEq_trans [
      h2.andE₂,
      scaleMat_congr_matEq (rationalEq_refl _) hsq,
      matEq_symm h4.andE₂])
    exact ipra_chain matEq_trans [h1, hprod_eq, h3]
  have hcongr := kernelEval_eq_rem_of_code ordE hm k hdeg
    (by ipra_derive [ordE, iXe]; exact integer_product ordE.andE₂.andE₁ iXe iXe)
    (by
      ipra_derive [ordE, hm, it := k.integral, iXe, hemb_sq]
      have hK := kernel_full ordE (order_ideal ordE) it (le_of_lt hm.andE₁)
      exact code_congr_matEq hK.andE₁ hK.andE₂.andE₁ ordE.andE₂.andE₂.andE₂.andE₂
        (integer_product ordE.andE₂.andE₁ iXe iXe)
        (integer_scale d₀ ordE.andE₂.andE₂.andE₁) hemb_sq)
  have hrr : (rem (r * r) m ≐ rem d₀ m) ∈ theory D x := by
    ipra_derive [hmul, hcongr]; exact hmul.eqSymm.eqTrans hcongr
  ipra_derive [hlt, hrr]
  refine .orE (Foundations.BoundedReflection.ex_cases sqB m (pairT m d₀)) ?_ Prf.hyp0
  exact .botE _ ((sq_search_no_root Prf.hyp0 hlt.wk).impE hrr.wk)

end QuadraticSplitting

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
