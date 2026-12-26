import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CoprimeNormKernelAndOrderPairLabels
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.TraceOrderProgramBridge
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderNormPresentation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRepresented

/-! # Enlarged-order pullback of `PairLabels` and represented quotients for `TraceOrder`

1. **Section 1 (`EnlargedOrderEmbeddingAndCoprimeKernelInvariance`)**:
   - `embedEnlarged`, `subst_embedEnlarged`, `embedEnlarged_spec`, `embedEnlarged_unique`
   - Exact ring-homomorphism and norm-preservation laws:
     `embedEnlarged_unit`, `embedEnlarged_basis_mul`, `embedEnlarged_add`,
     `embedEnlarged_scale`, `embedEnlarged_mul`, `embedEnlarged_norm`
   - `coprimeNormClass_scale_coprime`, `coprimeNormClass_of_member_good`
   - `ClassPresentations.ideal_member_of_relativeSize`

2. **Section 2 (`EnlargedOrderPullbackAndTraceRepresentedQuotient`)**:
   - `enlargedPairReader`, `enlargedPairReader_at`, `enlargedPairRelation`
   - `OrderProgram.enlarged_pairLabels`
   - `OrderProgram.enlarged_represented_at`
   - `TraceOrder.representedQuotient_of_enlargedClassImage`
   - `TraceOrder.dvd_indexOrder_of_enlargedClassImage`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Analysis.RationalAlgebraQuotient (scalar view)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular (matAdd matAdd_congr_matEq)
open LeanProofs.IPRA.Analysis.RationalBoundedInputs
  (PairLabels ReductionAt accepted element principalRelation represented store
   subst_accepted subst_element capacity)
open LeanProofs.IPRA.Analysis.RationalCosetCode
  (latticeCoords latticeMem product_of_code_zero subst_latticeCoords)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalGaugeMinimum (image_adjugate)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect integer_mul integer_regular)
open LeanProofs.IPRA.Analysis.RationalKernelProduct (cancel_left)
open LeanProofs.IPRA.Analysis.RationalLevelBasis (cancel_scale)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_refl matEq_symm matEq_trans matMul matMul_assoc
   matMul_congr_left matMul_congr_right)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity (matMul_add_right scaleMat_add)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_congr nat_scale_mul)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (algMul regRep regRep_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_mul_right coprime_pow_left coprime_pow_right)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good good_of_split)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Exact ring embedding `p ↪ p.enlarged` and kernel invariance
-- ============================================================================

section EnlargedOrderEmbeddingAndCoprimeKernelInvariance

/-- Coordinates in the enlarged overorder `p.enlarged` of an element `X` of `p`. -/
def embedEnlarged {n : ℕ} (basis d denom X : PTm n) : PTm n :=
  latticeCoords basis d (scaleMat (natCode denom) X d one)

ipra_subst embedEnlarged [subst_latticeCoords, subst_scaleMat, subst_natCode]

variable {M : PRAModel} {x : M.V} {p : OrderProgram}

/-- `embedEnlarged` yields an integral column of `p.enlarged` satisfying
`p.basis * embedEnlarged(X) = p.denom • X`. -/
theorem embedEnlarged_spec {X : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (ix : integerRect X p.d one ∈ theory M x) :
    integerRect (embedEnlarged p.basis p.d p.denom X) p.d one ∈ theory M x ∧
      matEq (scaleMat (natCode p.denom) X p.d one)
        (matMul p.basis (embedEnlarged p.basis p.d p.denom X) p.d p.d one) p.d one
        ∈ theory M x := by
  have hmem := ipra_fact [ord, ix] =>
    product_of_code_zero (OrderProgram.basis_data (p := p) ord).andE₁
      (OrderProgram.basis_data (p := p) ord).andE₂.andE₁
      (integer_scale p.denom ix) (OrderProgram.basis_contains (p := p) ord ix)
  exact ⟨ipra_fact [hmem] => hmem.andE₁, ipra_fact [hmem] => hmem.andE₂⟩

/-- Uniqueness of coordinates in `p.enlarged`: any `Z` with `p.basis * Z = p.denom • X`
agrees with `embedEnlarged X`. -/
theorem embedEnlarged_unique {X Z : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (ix : integerRect X p.d one ∈ theory M x)
    (heq : matEq (scaleMat (natCode p.denom) X p.d one)
      (matMul p.basis Z p.d p.d one) p.d one ∈ theory M x) :
    matEq (embedEnlarged p.basis p.d p.denom X) Z p.d one ∈ theory M x := by
  have hspec := (embedEnlarged_spec ord ix).2
  ipra_derive [ord, hspec, heq]
  have nz := (OrderProgram.basis_data (p := p) ord).andE₂.andE₁
  exact cancel_left nz (matEq_trans (matEq_symm hspec) heq)

/-- `embedEnlarged` sends the unit of `p` to the unit of `p.enlarged`. -/
theorem embedEnlarged_unit (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    matEq (embedEnlarged p.basis p.d p.denom p.e) p.enlarged.e p.d one ∈ theory M x := by
  have ie : integerRect p.e p.d one ∈ theory M x := ipra_fact [ord] => ord.andE₂.andE₂.andE₁
  exact embedEnlarged_unique ord ie
    (ipra_fact [ord] => matEq_symm (OrderProgram.basis_data (p := p) ord).andE₂.andE₂)

/-- `embedEnlarged (p.basis * Z) = p.denom • Z`. -/
theorem embedEnlarged_basis_mul {Z : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (iz : integerRect Z p.d one ∈ theory M x) :
    matEq (embedEnlarged p.basis p.d p.denom (matMul p.basis Z p.d p.d one))
      (scaleMat (natCode p.denom) Z p.d one) p.d one ∈ theory M x := by
  have ix : integerRect (matMul p.basis Z p.d p.d one) p.d one ∈ theory M x :=
    ipra_fact [ord, iz] => integer_mul (OrderProgram.basis_data (p := p) ord).andE₁ iz
  refine embedEnlarged_unique ord ix ?_
  ipra_derive []
  exact matEq_symm (scaleMat_mul_left (natCode p.denom) p.basis Z p.d p.d one)

/-- `embedEnlarged` commutes with matrix addition on integral columns of `p`. -/
theorem embedEnlarged_add {X Y : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (ix : integerRect X p.d one ∈ theory M x)
    (iy : integerRect Y p.d one ∈ theory M x) :
    matEq (embedEnlarged p.basis p.d p.denom (matAdd X Y p.d one))
      (matAdd (embedEnlarged p.basis p.d p.denom X) (embedEnlarged p.basis p.d p.denom Y) p.d one)
      p.d one ∈ theory M x := by
  have ixy : integerRect (matAdd X Y p.d one) p.d one ∈ theory M x :=
    ipra_fact [ix, iy] => RationalIntegralBlocks.integer_add ix iy
  have h1 := (embedEnlarged_spec ord ix).2
  have h2 := (embedEnlarged_spec ord iy).2
  refine embedEnlarged_unique ord ixy ?_
  ipra_derive [h1, h2]
  exact matEq_trans (scaleMat_add (natCode p.denom) X Y p.d one)
    (matEq_trans (matAdd_congr_matEq h1 h2)
      (matEq_symm (matMul_add_right p.basis _ _ p.d p.d one)))

/-- `embedEnlarged` commutes with natural scalar multiplication on integral columns of `p`. -/
theorem embedEnlarged_scale {s X : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (ix : integerRect X p.d one ∈ theory M x) :
    matEq (embedEnlarged p.basis p.d p.denom (scaleMat (natCode s) X p.d one))
      (scaleMat (natCode s) (embedEnlarged p.basis p.d p.denom X) p.d one) p.d one
      ∈ theory M x := by
  have isx : integerRect (scaleMat (natCode s) X p.d one) p.d one ∈ theory M x :=
    ipra_fact [ix] => integer_scale s ix
  have h1 := (embedEnlarged_spec ord ix).2
  refine embedEnlarged_unique ord isx ?_
  ipra_derive [h1]
  exact matEq_trans
    (matEq_trans (nat_scale_mul p.denom s X p.d one)
      (matEq_trans (nat_scale_congr X p.d one (mul_comm p.denom s))
        (matEq_symm (nat_scale_mul s p.denom X p.d one))))
    (matEq_trans (scaleMat_congr_matEq (RationalDivision.rationalEq_refl (natCode s)) h1)
      (matEq_symm (scaleMat_mul_left (natCode s) p.basis _ p.d p.d one)))

/-- `embedEnlarged` is an exact ring homomorphism on integral columns of `p`:
`ι(X ·_p Y) = ι(X) ·_{p.enlarged} ι(Y)`. -/
theorem embedEnlarged_mul {X Y : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (ix : integerRect X p.d one ∈ theory M x)
    (iy : integerRect Y p.d one ∈ theory M x) :
    matEq (embedEnlarged p.basis p.d p.denom (algMul p.E p.d X Y))
      (algMul p.enlarged.E p.d
        (embedEnlarged p.basis p.d p.denom X)
        (embedEnlarged p.basis p.d p.denom Y)) p.d one ∈ theory M x := by
  have ixy : integerRect (algMul p.E p.d X Y) p.d one ∈ theory M x :=
    ipra_fact [ord, ix, iy] => integer_product ord.andE₂.andE₁ ix iy
  have h1 := (embedEnlarged_spec ord ix).2
  have h2 := (embedEnlarged_spec ord iy).2
  refine embedEnlarged_unique ord ixy ?_
  ipra_derive [ord, h1, h2]
  have hd : _ := (OrderProgram.chosen (p := p) ord).andE₂.andE₁
  have hchg := OrderProgram.basis_change (p := p) (embedEnlarged p.basis p.d p.denom X) ord
  apply cancel_scale hd
  -- RHS: `denom • (basis · (ι(X) ·_en ι(Y))) = (denom • basis) · (regRep_en(ι(X)) · ι(Y))`
  let Z₁ := embedEnlarged p.basis p.d p.denom X
  let Z₂ := embedEnlarged p.basis p.d p.denom Y
  have hRHS := matEq_trans
    (matEq_trans
      (scaleMat_mul_left (natCode p.denom) p.basis (algMul p.enlarged.E p.d Z₁ Z₂) p.d p.d one)
      (matEq_symm (scaleMat_mul_right (natCode p.denom) p.basis (algMul p.enlarged.E p.d Z₁ Z₂)
        p.d p.d one)))
    (matEq_trans
      (matEq_symm (matMul_assoc (scaleMat (natCode p.denom) p.basis p.d p.d)
        (regRep p.enlarged.E p.d Z₁) Z₂ p.d p.d p.d one))
      (matMul_congr_left Z₂ p.d p.d one hchg))
  -- Simplify `multiplied p.E p.basis p.d (basis · Z₁) · Z₂ = denom • (denom • (X ·_p Y))`
  have hRHS2 := matEq_trans hRHS
    (matEq_trans
      (matMul_assoc (regRep p.E p.d (matMul p.basis Z₁ p.d p.d one)) p.basis Z₂ p.d p.d p.d one)
      (matEq_trans
        (matMul_congr_left (matMul p.basis Z₂ p.d p.d one) p.d p.d one
          (RationalStarAlgebraTraceForm.regRep_congr_matEq (E := p.E) (matEq_symm h1)))
        (matEq_trans
          (matMul_congr_right (regRep p.E p.d (scaleMat (natCode p.denom) X p.d one))
            p.d p.d one (matEq_symm h2))
          (matEq_trans
            (matMul_congr_left (scaleMat (natCode p.denom) Y p.d one) p.d p.d one
              (regRep_scale (natCode p.denom) p.E p.d X))
            (matEq_trans
              (scaleMat_mul_right (natCode p.denom) (regRep p.E p.d X)
                (scaleMat (natCode p.denom) Y p.d one) p.d p.d one)
              (scaleMat_congr_matEq (RationalDivision.rationalEq_refl (natCode p.denom))
                (scaleMat_mul_left (natCode p.denom) (regRep p.E p.d X) Y p.d p.d one)))))))
  exact matEq_symm (matEq_trans (matEq_symm (scaleMat_mul_left (natCode p.denom) p.basis (algMul p.enlarged.E p.d Z₁ Z₂) p.d p.d one)) hRHS2)

/-- Exact norm preservation: `norm p.enlarged.E p.d (embedEnlarged ... X) = norm p.E p.d X`. -/
theorem embedEnlarged_norm {X : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (ix : integerRect X p.d one ∈ theory M x) :
    (norm p.enlarged.E p.d (embedEnlarged p.basis p.d p.denom X) ≐ norm p.E p.d X) ∈ theory M x := by
  obtain ⟨iz, heq⟩ := embedEnlarged_spec ord ix
  ipra_derive [ord, ix, iz, heq]
  have hd := (OrderProgram.chosen (p := p) ord).andE₂.andE₁
  have hbn := OrderProgram.basis_norm (p := p) (embedEnlarged p.basis p.d p.denom X) ord iz
  have hsc : _ := (norm_congr p.E (matEq_symm heq)).eqTrans
    (norm_scale (c := p.denom) ord.andE₂.andE₁ ix (matEq_refl _ p.d one))
  exact Common.mul_cancel_eq (Common.pos_of_one_le (pw_one_le hd p.d)) (hbn.eqSymm.eqTrans hsc)

/-- Scaling by a scalar `c ≥ 1` coprime to `r` preserves `good r (norm ...)` and `coprimeNormClass`. -/
theorem coprimeNormClass_scale_coprime {E e d D r c Z : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (iz : integerRect Z d one ∈ theory M x)
    (okZ : good r (norm E d Z) ∈ theory M x)
    (hc : le one c ∈ theory M x)
    (hcop_rc : (gcd r c ≐ one) ∈ theory M x) :
    let Y := scaleMat (natCode c) Z d one
    good r (norm E d Y) ∈ theory M x ∧
      (coprimeNormClass E e d D r Y ≐ coprimeNormClass E e d D r Z) ∈ theory M x := by
  intro Y
  have hr : le one r ∈ theory M x := ipra_fact [okZ] => okZ.andE₁
  have hq : le one (quo (norm E d Z) r) ∈ theory M x := ipra_fact [okZ] => okZ.andE₂.andE₁
  have hne : (norm E d Z ≐ r * quo (norm E d Z) r) ∈ theory M x :=
    ipra_fact [okZ] => okZ.andE₂.andE₂.andE₁
  have hcop_q : (gcd r (quo (norm E d Z) r) ≐ one) ∈ theory M x :=
    ipra_fact [okZ] => okZ.andE₂.andE₂.andE₂
  have iy : integerRect Y d one ∈ theory M x := ipra_fact [iz] => integer_scale c iz
  have hny_eq : (norm E d Y ≐ r * (pw c d * quo (norm E d Z) r)) ∈ theory M x :=
    ipra_fact [ord, iz, hne] =>
      (norm_scale (c := c) ord.andE₂.andE₁ iz (matEq_refl Y d one)).eqTrans
        ((congrMul (.eqRefl (pw c d)) hne).eqTrans (by ipra_ring))
  have hcq_pos : le one (pw c d * quo (norm E d Z) r) ∈ theory M x :=
    ipra_fact [hc, hq] => Common.one_le_mul _ _ (pw_one_le hc d) hq
  have hcop_cq : (gcd r (pw c d * quo (norm E d Z) r) ≐ one) ∈ theory M x :=
    ipra_fact [hcop_rc, hcop_q] =>
      coprime_mul_right (coprime_pow_right hcop_rc d) hcop_q
  have okY : good r (norm E d Y) ∈ theory M x :=
    ipra_fact [hr, hcq_pos, hny_eq, hcop_cq] =>
      good_of_split hr hcq_pos hny_eq hcop_cq
  -- Show `unitInverse E e d Y = pw c (pred d) • unitInverse E e d Z`.
  have hinv_eq : matEq (unitInverse E e d Y)
      (scaleMat (natCode (pw c (pred d))) (unitInverse E e d Z) d one) d one ∈ theory M x := by
    ipra_derive [ord, iz, iy, hc, hr, hq, hne, hny_eq, hcq_pos]
    have c_alg := ord.andE₁.andE₁
    have base := ord.andE₂.andE₁
    have hd_pos := Common.pos_of_one_le ord.andE₂.andE₂.andE₂.andE₂
    have hnz : _ := le_congr (.eqRefl one) hne.eqSymm (Common.one_le_mul _ _ hr hq)
    have hny : _ := le_congr (.eqRefl one) hny_eq.eqSymm (Common.one_le_mul _ _ hr hcq_pos)
    have hcd : _ := (congrAp2 powF hd_pos (.eqRefl c)).eqTrans
      ((pw_succ c (pred d)).eqTrans (mul_comm _ c))
    have hyy : _ ⊢[PRAAx] matEq (algMul E d Y (unitInverse E e d Y))
        (scaleMat (natCode ((c * pw c (pred d)) * norm E d Z)) e d one) d one :=
      matEq_trans (image_adjugate e (integer_regular base iy) hny)
        (nat_scale_congr e d one
          ((norm_scale (c := c) base iz (matEq_refl Y d one)).eqTrans
            (congrMul hcd (.eqRefl (norm E d Z)))))
    have hzz : _ ⊢[PRAAx] matEq (algMul E d Z (unitInverse E e d Z))
        (scaleMat (natCode (norm E d Z)) e d one) d one :=
      image_adjugate e (integer_regular base iz) hnz
    apply cancel_left hny
    change _ ⊢[PRAAx] matEq (algMul E d Y (unitInverse E e d Y))
      (algMul E d Y (scaleMat (natCode (pw c (pred d))) (unitInverse E e d Z) d one)) d one
    dsimp only [Y] at hyy ⊢
    ipra_alg_expr c_alg with [hyy, hzz]
    rw [scalar_natCode_mul c_alg (c * pw c (pred d)) (norm E d Z),
        scalar_natCode_mul c_alg c (pw c (pred d))] at hyy
    linear_combination hyy -
      (scalar c_alg (natCode c) * scalar c_alg (natCode (pw c (pred d)))) * hzz
  have hinc : ∀ {W}, InIdeal M x (coprimeNormKernel E e d r Z) d W →
      InIdeal M x (coprimeNormKernel E e d r Y) d W := by
    intro W hW
    obtain ⟨V, iv, hzv⟩ := (coprimeNormKernel_mem_iff ord iz okZ hW.integral).mp hW
    have hv' : integerRect (scaleMat (natCode (pw c (pred d))) V d one) d one ∈ theory M x :=
      ipra_fact [iv] => integer_scale (pw c (pred d)) iv
    refine (coprimeNormKernel_mem_iff ord iy okY hW.integral).mpr
      ⟨scaleMat (natCode (pw c (pred d))) V d one, hv', ?_⟩
    ipra_derive [ord, hinv_eq, hzv]
    have c_alg := ord.andE₁.andE₁
    ipra_alg_expr c_alg with [hinv_eq, hzv]
    linear_combination hinv_eq * view c_alg W + scalar c_alg (natCode (pw c (pred d))) * hzv
  have hKZ := coprimeNormKernel_full ord iz okZ
  have hKY := coprimeNormKernel_full ord iy okY
  have hcol := columns_of_members ord hKZ hinc
  have hwt : (weight (coprimeNormKernel E e d r Y) d ≐
      weight (coprimeNormKernel E e d r Z) d) ∈ theory M x :=
    ipra_fact [wY := coprimeNormKernel_weight ord iy okY,
               wZ := coprimeNormKernel_weight ord iz okZ] => wY.eqTrans wZ.eqSymm
  have hcls : (coprimeNormClass E e d D r Z ≐ coprimeNormClass E e d D r Y) ∈ theory M x :=
    class_of_inclusion (q := ⟨E, e, d, D⟩) ord hKY hKZ hcol hwt
  exact ⟨okY, ipra_fact [hcls] => hcls.eqSymm⟩

private theorem member_good_adj {n : ℕ} {Γ : List (Fm PTm n)} {E e d D r q X Z V : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (hr : Γ ⊢[PRAAx] le one r) (hqZ : Γ ⊢[PRAAx] le one q)
    (hneZ : Γ ⊢[PRAAx] norm E d Z ≐ r * q)
    (hxz : Γ ⊢[PRAAx] matEq (algMul E d (unitInverse E e d X) Z) (scaleMat (natCode r) V d one) d one) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode q) (unitInverse E e d X) d one)
      (algMul E d V (unitInverse E e d Z)) d one := by
  have c_alg := ord.andE₁.andE₁
  have hnz := le_congr (.eqRefl one) hneZ.eqSymm (Common.one_le_mul _ _ hr hqZ)
  have hzz : Γ ⊢[PRAAx] matEq (algMul E d Z (unitInverse E e d Z))
      (scaleMat (natCode (r * q)) e d one) d one :=
    matEq_trans (image_adjugate e (integer_regular ord.andE₂.andE₁ iz) hnz)
      (nat_scale_congr e d one hneZ)
  apply cancel_scale hr
  ipra_alg_expr c_alg with [hzz, hxz]
  rw [scalar_natCode_mul c_alg r q] at hzz
  linear_combination -hzz * view c_alg (unitInverse E e d X)
    + hxz * view c_alg (unitInverse E e d Z)

/-- Any member `Z` of `coprimeNormKernel E e d r X` with `good r (norm E d Z)` has the same
`coprimeNormClass` as `X`. -/
theorem coprimeNormClass_of_member_good {E e d D r X Z : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (okX : good r (norm E d X) ∈ theory M x)
    (iz : integerRect Z d one ∈ theory M x) (okZ : good r (norm E d Z) ∈ theory M x)
    (hz : InIdeal M x (coprimeNormKernel E e d r X) d Z) :
    (coprimeNormClass E e d D r Z ≐ coprimeNormClass E e d D r X) ∈ theory M x := by
  have hr : le one r ∈ theory M x := ipra_fact [okX] => okX.andE₁
  have hqZ : le one (quo (norm E d Z) r) ∈ theory M x := ipra_fact [okZ] => okZ.andE₂.andE₁
  have hneZ : (norm E d Z ≐ r * quo (norm E d Z) r) ∈ theory M x :=
    ipra_fact [okZ] => okZ.andE₂.andE₂.andE₁
  have hcopZ : (gcd r (quo (norm E d Z) r) ≐ one) ∈ theory M x :=
    ipra_fact [okZ] => okZ.andE₂.andE₂.andE₂
  obtain ⟨V, iv, hxz⟩ := (coprimeNormKernel_mem_iff ord ix okX iz).mp hz
  have hqX_eq : matEq (scaleMat (natCode (quo (norm E d Z) r)) (unitInverse E e d X) d one)
      (algMul E d V (unitInverse E e d Z)) d one ∈ theory M x :=
    ipra_fact [ord, iz, hr, hqZ, hneZ, hxz] =>
      member_good_adj ord iz hr hqZ hneZ hxz
  have hinc : ∀ {W}, InIdeal M x (coprimeNormKernel E e d r Z) d W →
      InIdeal M x (coprimeNormKernel E e d r X) d W := by
    intro W hW
    obtain ⟨U, iu, hzw⟩ := (coprimeNormKernel_mem_iff ord iz okZ hW.integral).mp hW
    have hsc : matEq (scaleMat (natCode (quo (norm E d Z) r))
        (algMul E d (unitInverse E e d X) W) d one)
        (scaleMat (natCode r) (algMul E d V U) d one) d one ∈ theory M x := by
      ipra_derive [ord, hqX_eq, hzw]
      have c_alg := ord.andE₁.andE₁
      ipra_alg_expr c_alg with [hqX_eq, hzw]
      linear_combination hqX_eq * view c_alg W + view c_alg V * hzw
    have hix' : integerRect (unitInverse E e d X) d one ∈ theory M x :=
      ipra_fact [ord, ix, okX] =>
        integer_mul
          (RationalIntegralAdjugate.integral (integer_regular ord.andE₂.andE₁ ix)
            (le_congr (.eqRefl one) okX.andE₂.andE₂.andE₁.eqSymm
              (Common.one_le_mul _ _ okX.andE₁ okX.andE₂.andE₁)))
          ord.andE₂.andE₂.andE₁
    have iw1 : integerRect (algMul E d (unitInverse E e d X) W) d one ∈ theory M x :=
      ipra_fact [ord, hix', iw := hW.integral] => integer_product ord.andE₂.andE₁ hix' iw
    have iv1 : integerRect (algMul E d V U) d one ∈ theory M x :=
      ipra_fact [ord, iv, iu] => integer_product ord.andE₂.andE₁ iv iu
    obtain ⟨U', iu', heq⟩ := dvd_alg_of_coprime_scale ord hr hcopZ iw1 iv1 hsc
    exact (coprimeNormKernel_mem_iff ord ix okX hW.integral).mpr ⟨U', iu', heq⟩
  have hKX := coprimeNormKernel_full ord ix okX
  have hKZ := coprimeNormKernel_full ord iz okZ
  have hcol := columns_of_members ord hKZ hinc
  have hwt : (weight (coprimeNormKernel E e d r X) d ≐
      weight (coprimeNormKernel E e d r Z) d) ∈ theory M x :=
    ipra_fact [wX := coprimeNormKernel_weight ord ix okX,
               wZ := coprimeNormKernel_weight ord iz okZ] => wX.eqTrans wZ.eqSymm
  exact class_of_inclusion (q := ⟨E, e, d, D⟩) ord hKX hKZ hcol hwt

/-- Every full ideal `A` contains an integral element `Z` of norm
`weight A d * classRelativeSize E e d D k (classIndex E e d D A)`. -/
theorem ClassPresentations.ideal_member_of_relativeSize {E e d D k A : PTm 1}
    (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) :
    ∃ Z, InIdeal M x A d Z ∧
      (norm E d Z ≐ weight A d * classRelativeSize E e d D k (classIndex E e d D A))
        ∈ theory M x := by
  have idx := ipra_fact [ord, a] => class_list ord a
  obtain ⟨on, hit⟩ := Foundations.GeneratedModels.mem_and_iff.mp
    (Foundations.GeneratedModels.mem_and_iff.mp idx).2
  have b := ipra_fact [ord, on] => (class_entry ord on).andE₂.andE₁
  have pr := h.read on
  have tr := ipra_fact [ord, a, b, hit, iy := pr.integral.1, my := pr.member] =>
    send_size ord a b hit iy my
  obtain ⟨iz, t⟩ := Foundations.GeneratedModels.mem_and_iff.mp tr
  obtain ⟨mz, eq⟩ := Foundations.GeneratedModels.mem_and_iff.mp t
  exact ⟨_, ⟨iz, mz⟩, ipra_fact [ord, a, iz, mz, eq] =>
    (ideal_relative_exact ord a iz mz).eqSymm.eqTrans (congrMul (.eqRefl _) eq.eqSymm)⟩

/-- Congruence in the second argument of `CoprimeFactor.good`. -/
theorem good_congr_right {n : ℕ} {Γ : List (Fm PTm n)} {r a b : PTm n}
    (hab : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] good r a) : Γ ⊢[PRAAx] good r b :=
  eqSubst1_of_eq (good (Syn.shift r) (var 0))
    (by simp only [DiophantineNumberTheory.CoprimeFactor.subst_good, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift])
    (by simp only [DiophantineNumberTheory.CoprimeFactor.subst_good, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift])
    hab h

/-- Matrix equality preserves `coprimeNormClass` (corollary of `coprimeNormClass_transport`
with `D₀ = 0`). -/
theorem coprimeNormClass_congr_matEq {E e d D r X Y : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (okX : good r (norm E d X) ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) (heq : matEq X Y d one ∈ theory M x) :
    (coprimeNormClass E e d D r X ≐ coprimeNormClass E e d D r Y) ∈ theory M x := by
  have okY : good r (norm E d Y) ∈ theory M x :=
    ipra_fact [heq, okX] => good_congr_right (norm_congr E heq) okX
  have id0 : integerRect (RationalBlockTriangular.zeroMat d one) d one ∈ theory M x :=
    of_derivation .nil (RationalIntegralBlocks.integer_zero d one)
  have hshift : matEq Y
      (matAdd X (scaleMat (natCode (r * r)) (RationalBlockTriangular.zeroMat d one) d one) d one)
      d one ∈ theory M x := by
    ipra_derive [ord, heq]
    have c_alg := ord.andE₁.andE₁
    ipra_alg_expr c_alg with [heq]
    linear_combination -heq
  exact coprimeNormClass_transport ord (of_derivation .nil (.eqRefl r)) ix okX iy okY id0 hshift

/-- Matrix equality is preserved by `embedEnlarged`. -/
theorem embedEnlarged_congr {X Y : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (ix : integerRect X p.d one ∈ theory M x)
    (iy : integerRect Y p.d one ∈ theory M x)
    (heq : matEq X Y p.d one ∈ theory M x) :
    matEq (embedEnlarged p.basis p.d p.denom X) (embedEnlarged p.basis p.d p.denom Y) p.d one
      ∈ theory M x := by
  have hy := (embedEnlarged_spec ord iy).2
  refine embedEnlarged_unique ord ix ?_
  ipra_derive [heq, hy]
  exact matEq_trans (scaleMat_congr_matEq (RationalDivision.rationalEq_refl (natCode p.denom)) heq) hy

end EnlargedOrderEmbeddingAndCoprimeKernelInvariance

-- ============================================================================
-- Section 2: Enlarged-order pullback of `PairLabels` & `representedQuotient`
-- ============================================================================

section EnlargedOrderPullbackAndTraceRepresentedQuotient

open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInto)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)

/-- Finite reader on `p` pulling back `b.label ∘ coprimeNormClass` from `p.enlarged`
along `embedEnlarged`. -/
def enlargedPairReader (p : OrderProgram) (b : ClassImage) (C : PTm 1) : PTm 2 :=
  let up (t : PTm 1) := inst1 t (var 1)
  inst2 b.encoder
    (coprimeNormClass (up b.E) (up b.e) (up b.d) (up b.D)
      (accepted (up p.E) (up p.d) (up C) (var 0))
      (embedEnlarged (up p.basis) (up p.d) (up p.denom)
        (element (up p.E) (up p.e) (up p.d) (up C) (var 0))))
    (var 1)

theorem enlargedPairReader_at (p : OrderProgram) (b : ClassImage) (C a : PTm 1) :
    inst2 (enlargedPairReader p b C) a (var 0) =
      b.label (coprimeNormClass b.E b.e b.d b.D
        (accepted p.E p.d C a)
        (embedEnlarged p.basis p.d p.denom (element p.E p.e p.d C a))) := by
  change Syn.subst ![a, var 0] (enlargedPairReader p b C) = _
  simp only [enlargedPairReader, subst_inst2, subst_coprimeNormClass, subst_accepted,
    subst_embedEnlarged, subst_element, subst_inst1, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, inst1_var, ClassImage.encoder_at]

/-- Semantic pair-label relation on `p` pulled back from a `ClassImage` `b` on `p.enlarged`. -/
def enlargedPairRelation (p : OrderProgram) (b : ClassImage) (M : PRAModel) (x : M.V)
    (r X i : PTm 1) : Prop :=
  integerRect X p.d one ∈ theory M x ∧
    good r (norm p.E p.d X) ∈ theory M x ∧
    (b.label (coprimeNormClass b.E b.e b.d b.D r
      (embedEnlarged p.basis p.d p.denom X)) ≐ i) ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {b : ClassImage} {k C d₀ : PTm 1}

/-- Pullback of Wave 112's `PairLabels` from any `ClassImage` `b` on `p.enlarged` to `p`. -/
theorem OrderProgram.enlarged_pairLabels
    (hE : b.E = p.enlarged.E) (he : b.e = p.enlarged.e)
    (hd : b.d = p.d) (hD : b.D = p.enlarged.D)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (pres : ClassPresentations M x b.E b.e b.d b.D k)
    (c : b.ProductCongruence M x k)
    (red : ReductionAt M x p.E p.e p.d C d₀) :
    PairLabels M x p.E p.e p.d C (enlargedPairReader p b C) (b.completionOp k) (var 0)
      (enlargedPairRelation p b M x) := by
  have ord_en : orderData b.E b.e b.d b.D ∈ theory M x := by
    rw [hE, he, hd, hD]
    exact ipra_fact [ord] => OrderProgram.enlarged_data (p := p) ord
  have hnorm_en : ∀ {X}, integerRect X p.d one ∈ theory M x →
      (norm b.E b.d (embedEnlarged p.basis p.d p.denom X) ≐ norm p.E p.d X) ∈ theory M x := by
    intro X ix
    rw [hE, hd]
    exact embedEnlarged_norm ord ix
  have hgood_en : ∀ {r X}, integerRect X p.d one ∈ theory M x →
      good r (norm p.E p.d X) ∈ theory M x →
      good r (norm b.E b.d (embedEnlarged p.basis p.d p.denom X)) ∈ theory M x := by
    intro r X ix ok
    exact ipra_fact [hn := hnorm_en ix, ok] => good_congr_right hn.eqSymm ok
  have hiz_en : ∀ {X}, integerRect X p.d one ∈ theory M x →
      integerRect (embedEnlarged p.basis p.d p.denom X) b.d one ∈ theory M x := by
    intro X ix
    rw [hd]
    exact (embedEnlarged_spec ord ix).1
  refine ⟨?_, ?_, ?_⟩
  · intro a _
    obtain ⟨ix, gc⟩ := red.prepared a
    refine ⟨ix, ipra_fact [gc] => gc.andE₁, ?_⟩
    rw [enlargedPairReader_at]
    exact of_derivation .nil (.eqRefl _)
  · intro r s X Y i D₀ hs ix okX iy okY id0 hshift
    have iX := hiz_en ix
    have iY := hiz_en iy
    have iD := hiz_en id0
    have okX' := hgood_en ix okX
    have okY' := hgood_en iy okY
    have hshift_en : matEq (embedEnlarged p.basis p.d p.denom Y)
        (matAdd (embedEnlarged p.basis p.d p.denom X)
          (scaleMat (natCode (r * r)) (embedEnlarged p.basis p.d p.denom D₀) b.d one) b.d one)
        b.d one ∈ theory M x := by
      rw [hd]
      have isd : integerRect (scaleMat (natCode (r * r)) D₀ p.d one) p.d one ∈ theory M x :=
        ipra_fact [id0] => integer_scale (r * r) id0
      have h1 := embedEnlarged_congr ord iy
        (ipra_fact [ix, isd] => RationalIntegralBlocks.integer_add ix isd) hshift
      have h2 := embedEnlarged_add ord ix isd
      have h3 := embedEnlarged_scale (s := r * r) ord id0
      ipra_derive [h1, h2, h3]
      exact matEq_trans h1
        (matEq_trans h2 (matAdd_congr_matEq (matEq_refl _ _ _) h3))
    have heq := coprimeNormClass_transport ord_en hs iX okX' iY okY' iD hshift_en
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
    have iw : integerRect W p.d one ∈ theory M x := ipra_fact [hpr] => hpr.andE₁
    have hnw : (norm p.E p.d W ≐ t * h) ∈ theory M x := ipra_fact [hpr] => hpr.andE₂.andE₁
    have hu : le one u ∈ theory M x := ipra_fact [hpr] => hpr.andE₂.andE₂.andE₁
    have hcop_u : (gcd u (t * h) ≐ one) ∈ theory M x :=
      ipra_fact [hpr] => hpr.andE₂.andE₂.andE₂.andE₁
    have hrel : matEq (algMul p.E p.d β Z) (scaleMat (natCode u) W p.d one) p.d one ∈ theory M x :=
      ipra_fact [hpr] => hpr.andE₂.andE₂.andE₂.andE₂
    let β₀ := algMul p.E p.d X Y
    have iβ : integerRect β₀ p.d one ∈ theory M x :=
      ipra_fact [ord, ix, iy] => integer_product ord.andE₂.andE₁ ix iy
    have hrel₀ : matEq (algMul p.E p.d β₀ Z) (scaleMat (natCode u) W p.d one) p.d one
        ∈ theory M x := by
      ipra_derive [ord, hβ, hrel]
      have c_alg := ord.andE₁.andE₁
      dsimp only [β₀]
      ipra_alg_expr c_alg with [hβ, hrel]
      linear_combination hβ * view c_alg Z + hrel
    have iX := hiz_en ix
    have iY := hiz_en iy
    have iZ := hiz_en iz
    have iW := hiz_en iw
    have okX' := hgood_en ix okX
    have okY' := hgood_en iy okY
    have okZ' := hgood_en iz okZ
    have hβ_en : matEq (algMul b.E b.d (embedEnlarged p.basis p.d p.denom X)
        (embedEnlarged p.basis p.d p.denom Y))
        (embedEnlarged p.basis p.d p.denom β₀) b.d one ∈ theory M x := by
      rw [hE, hd]
      have h1 := embedEnlarged_mul ord ix iy
      exact ipra_fact [h1] => matEq_symm h1
    have hrel_en : matEq (algMul b.E b.d (embedEnlarged p.basis p.d p.denom β₀)
        (embedEnlarged p.basis p.d p.denom Z))
        (scaleMat (natCode u) (embedEnlarged p.basis p.d p.denom W) b.d one) b.d one ∈ theory M x := by
      rw [hE, hd]
      have h1 := embedEnlarged_mul ord iβ iz
      have h2 := embedEnlarged_congr ord
        (ipra_fact [ord, iβ, iz] => integer_product ord.andE₂.andE₁ iβ iz)
        (ipra_fact [iw] => integer_scale u iw) hrel₀
      have h3 := embedEnlarged_scale (s := u) ord iw
      exact ipra_fact [h1, h2, h3] => matEq_trans (matEq_symm h1) (matEq_trans h2 h3)
    have hnw_en : (norm b.E b.d (embedEnlarged p.basis p.d p.denom W) ≐ t * h) ∈ theory M x :=
      ipra_fact [hn := hnorm_en iw, hnw] => hn.eqTrans hnw
    have hpr_en : principalRelation b.E b.d (embedEnlarged p.basis p.d p.denom β₀) t
        (embedEnlarged p.basis p.d p.denom Z) h (embedEnlarged p.basis p.d p.denom W) u
        ∈ theory M x :=
      ipra_fact [iW, hnw_en, hu, hcop_u, hrel_en] =>
        ipra_and [iW, hnw_en, hu, hcop_u, hrel_en]
    have hcX := coprimeNormClass_active ord_en iX okX'
    have hcY := coprimeNormClass_active ord_en iY okY'
    have hcZ := coprimeNormClass_active ord_en iZ okZ'
    have htrip := coprimeNormClass_principal_triple ord_en pres iX okX' iY okY' iZ okZ' ht hβ_en hpr_en
    have hcomp := c.completionOp_mul_inv ord_en pres hcX hcY hcZ htrip
    exact ipra_fact [hk, hcomp, hi, hj] =>
      hk.eqSymm.eqTrans (hcomp.eqTrans (congrInst3 (b.completionOp k) hi hj (.eqRefl (var 0))))

/-- `enlargedPairReader p b C` evaluates to `0` at the stored unit address of `p`. -/
theorem enlargedPairReader_unit
    (hE : b.E = p.enlarged.E) (he : b.e = p.enlarged.e)
    (hd : b.d = p.d) (hD : b.D = p.enlarged.D)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (red : ReductionAt M x p.E p.e p.d C d₀) :
    (inst2 (enlargedPairReader p b C) (store p.d C one p.e) (var 0) ≐ zero) ∈ theory M x := by
  have ord_en : orderData b.E b.e b.d b.D ∈ theory M x := by
    rw [hE, he, hd, hD]
    exact ipra_fact [ord] => OrderProgram.enlarged_data (p := p) ord
  rw [enlargedPairReader_at]
  have hsu : ((accepted p.E p.d C (store p.d C one p.e) ≐ one) ⋏
      matEq (element p.E p.e p.d C (store p.d C one p.e)) p.e p.d one) ∈ theory M x := by
    ipra_derive [hC := red.two_le]
    exact (RationalBoundedInputs.store_unit p.E p.e p.d (le_trans Common.one_le_two hC)).andE₂
  have hacc : (accepted p.E p.d C (store p.d C one p.e) ≐ one) ∈ theory M x :=
    ipra_fact [hsu] => hsu.andE₁
  have helm : matEq (element p.E p.e p.d C (store p.d C one p.e)) p.e p.d one ∈ theory M x :=
    ipra_fact [hsu] => hsu.andE₂
  have ie_el := (red.prepared (store p.d C one p.e)).1
  have ie_p : integerRect p.e p.d one ∈ theory M x := ipra_fact [ord] => ord.andE₂.andE₂.andE₁
  have hιe : matEq (embedEnlarged p.basis p.d p.denom (element p.E p.e p.d C (store p.d C one p.e)))
      b.e b.d one ∈ theory M x := by
    rw [he, hd]
    have h1 := embedEnlarged_congr ord ie_el ie_p helm
    have h2 := embedEnlarged_unit ord
    exact ipra_fact [h1, h2] => matEq_trans h1 h2
  have iιe : integerRect (embedEnlarged p.basis p.d p.denom
      (element p.E p.e p.d C (store p.d C one p.e))) b.d one ∈ theory M x := by
    rw [hd]; exact (embedEnlarged_spec ord ie_el).1
  have hnm : (norm b.E b.d (embedEnlarged p.basis p.d p.denom
      (element p.E p.e p.d C (store p.d C one p.e))) ≐ one) ∈ theory M x :=
    ipra_fact [ord_en, hιe] =>
      (norm_congr b.E hιe).eqTrans (norm_unit ord_en.andE₁.andE₁.andE₁ ord_en.andE₂.andE₁
        ord_en.andE₂.andE₂.andE₁)
  have h0 : (coprimeNormClass b.E b.e b.d b.D
      (accepted p.E p.d C (store p.d C one p.e))
      (embedEnlarged p.basis p.d p.denom (element p.E p.e p.d C (store p.d C one p.e))) ≐
      coprimeNormClass b.E b.e b.d b.D one
      (embedEnlarged p.basis p.d p.denom (element p.E p.e p.d C (store p.d C one p.e))))
      ∈ theory M x :=
    ipra_fact [hacc] =>
      coprimeNormClass_congr_r (E := b.E) (e := b.e) (d := b.d) (D := b.D)
        (X := embedEnlarged p.basis p.d p.denom (element p.E p.e p.d C (store p.d C one p.e))) hacc
  have h1 := coprimeNormClass_of_norm_eq ord_en iιe (of_derivation .nil (le_refl one)) hnm
  have hcls := ipra_fact [h0, h1] => h0.eqTrans h1
  exact ipra_fact [hl := b.label_congr hcls, ord_en] =>
    hl.eqTrans (ClassImage.label_principal (b := b) ord_en)

/-- Every target label `i < b.card` is represented on the original order `p` by a coprime-norm
element `X_orig = p.basis * Z₂`, lifting Wave 112's `represented_coprime` from `p.enlarged` to `p`. -/
theorem OrderProgram.enlarged_represented_at {i : PTm 1}
    (hE : b.E = p.enlarged.E) (he : b.e = p.enlarged.e)
    (hd : b.d = p.d) (hD : b.D = p.enlarged.D)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hi : lt i b.card ∈ theory M x) :
    represented M x p.E p.d (enlargedPairRelation p b M x) i := by
  have ord_en : orderData b.E b.e b.d b.D ∈ theory M x := by
    rw [hE, he, hd, hD]
    exact ipra_fact [ord] => OrderProgram.enlarged_data (p := p) ord
  have hdenom : le one p.denom ∈ theory M x :=
    ipra_fact [ord] => (OrderProgram.chosen (p := p) ord).andE₂.andE₁
  have hD_pos : le one (classDenominator b.d b.D) ∈ theory M x :=
    of_derivation .nil (classDenominator_pos b.d b.D)
  -- Step 1: pick `k₁ = (2 * p.denom) * classDenominator` and represent `a_tgt = b.decode i`.
  have h2d_pos : le one (two * p.denom) ∈ theory M x :=
    ipra_fact [hdenom] => Common.one_le_mul two p.denom Common.one_le_two hdenom
  let k₁ := (two * p.denom) * classDenominator b.d b.D
  have hk₁_two : le two k₁ ∈ theory M x :=
    ipra_fact [hdenom, hD_pos] =>
      le_congr (Common.mul_one_right two) (.eqRefl k₁)
        (Common.mul_le_mul
          (le_congr (Common.mul_one_right two) (.eqRefl _) (Common.mul_le_mul (le_refl two) hdenom))
          hD_pos)
  have pres₁ : ClassPresentations M x b.E b.e b.d b.D k₁ := by
    dsimp only [k₁]
    rw [hE, he, hd, hD]
    exact OrderProgram.enlarged_multiple (p := p) ord h2d_pos
  have ds := ipra_fact [ord_en, hi] => ClassImage.decode_spec ord_en hi
  have ha_tgt : (classBit b.E b.e b.d b.D (b.decode i) ≐ one) ∈ theory M x :=
    ipra_fact [ds] => ds.andE₁
  have hl_tgt : (b.label (b.decode i) ≐ i) ∈ theory M x :=
    ipra_fact [ds] => ds.andE₂
  obtain ⟨s₁, X₁, ix₁, ok₁, hcop_k₁, hcls₁⟩ := pres₁.represented_coprime ord_en hk₁_two ha_tgt
  have hs₁_pos : le one s₁ ∈ theory M x := ipra_fact [ok₁] => ok₁.andE₁
  have hcop_denom_s₁ : (gcd p.denom s₁ ≐ one) ∈ theory M x :=
    ipra_fact [hcop_k₁] =>
      Gcd.coprime_divisors hcop_k₁
        (dvd_of_multiple (k := two * classDenominator b.d b.D) (show _ ⊢[PRAAx] k₁ ≐ _ by dsimp only [k₁]; ipra_ring))
        (dvd_refl s₁)
  -- Step 2: on `J = K(s₁, X₁)`, pick `k₂ = (2 * s₁ * p.denom) * classDenominator` to find
  -- `Z₂ ∈ J` with `norm Z₂ = s₁ * s₂` and `gcd s₁ s₂ = 1`.
  let J := coprimeNormKernel b.E b.e b.d s₁ X₁
  have hJ : fullIdeal b.E J b.d ∈ theory M x := coprimeNormKernel_full ord_en ix₁ ok₁
  have hwtJ : (weight J b.d ≐ s₁) ∈ theory M x := coprimeNormKernel_weight ord_en ix₁ ok₁
  have hJ_active : (classBit b.E b.e b.d b.D (classIndex b.E b.e b.d b.D J) ≐ one) ∈ theory M x :=
    coprimeNormClass_active ord_en ix₁ ok₁
  have h2sd_pos : le one (two * s₁ * p.denom) ∈ theory M x :=
    ipra_fact [hs₁_pos, hdenom] =>
      Common.one_le_mul _ _ (Common.one_le_mul two s₁ Common.one_le_two hs₁_pos) hdenom
  let k₂ := (two * s₁ * p.denom) * classDenominator b.d b.D
  have hk₂_two : le two k₂ ∈ theory M x :=
    ipra_fact [hs₁_pos, hdenom, hD_pos] =>
      le_congr (Common.mul_one_right two) (.eqRefl k₂)
        (Common.mul_le_mul
          (le_congr (Common.mul_one_right two) (.eqRefl _)
            (Common.mul_le_mul
              (le_congr (Common.mul_one_right two) (.eqRefl _) (Common.mul_le_mul (le_refl two) hs₁_pos))
              hdenom))
          hD_pos)
  have pres₂ : ClassPresentations M x b.E b.e b.d b.D k₂ := by
    dsimp only [k₂]
    rw [hE, he, hd, hD]
    exact OrderProgram.enlarged_multiple (p := p) ord h2sd_pos
  obtain ⟨Z₂, hZ₂_in, hnmZ₂_raw⟩ := pres₂.ideal_member_of_relativeSize ord_en hJ
  let s₂ := classRelativeSize b.E b.e b.d b.D k₂ (classIndex b.E b.e b.d b.D J)
  have hnmZ₂ : (norm b.E b.d Z₂ ≐ s₁ * s₂) ∈ theory M x :=
    ipra_fact [hnmZ₂_raw, hwtJ] => hnmZ₂_raw.eqTrans (congrMul hwtJ (.eqRefl s₂))
  have hcop_k₂ : (gcd k₂ s₂ ≐ one) ∈ theory M x :=
    (pres₂.coprime ord_en hJ_active (of_derivation .nil (dvd_refl k₂))).2
  have hs₂_pos : le one s₂ ∈ theory M x := by
    ipra_derive [hk₂_two, hcop_k₂]
    refine .orE (zero_or_succ s₂) ?_
      (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred s₂)))
    exact ((Gcd.zero_not_coprime hk₂_two.wk).impE
      ((Gcd.gcd_comm zero k₂).eqTrans
        ((Gcd.congrGcd (.eqRefl k₂) Prf.hyp0.eqSymm).eqTrans hcop_k₂.wk))).botE _
  have hcop_s₁_s₂ : (gcd s₁ s₂ ≐ one) ∈ theory M x :=
    ipra_fact [hcop_k₂] =>
      Gcd.coprime_divisors hcop_k₂
        (dvd_of_multiple (k := two * p.denom * classDenominator b.d b.D) (show _ ⊢[PRAAx] k₂ ≐ _ by dsimp only [k₂]; ipra_ring))
        (dvd_refl s₂)
  have okZ₂ : good s₁ (norm b.E b.d Z₂) ∈ theory M x :=
    ipra_fact [hs₁_pos, hs₂_pos, hnmZ₂, hcop_s₁_s₂] =>
      good_of_split hs₁_pos hs₂_pos hnmZ₂ hcop_s₁_s₂
  have hclsZ₂ : (coprimeNormClass b.E b.e b.d b.D s₁ Z₂ ≐ b.decode i) ∈ theory M x :=
    ipra_fact [h1 := coprimeNormClass_of_member_good ord_en ix₁ ok₁ hZ₂_in.integral okZ₂ hZ₂_in,
               hcls₁] => h1.eqTrans hcls₁
  -- Step 3: pull `Z₂` back to `X_orig = p.basis * Z₂` in `p`.
  have iz₂_p : integerRect Z₂ p.d one ∈ theory M x := by rw [← hd]; exact hZ₂_in.integral
  let X_orig := matMul p.basis Z₂ p.d p.d one
  have iX_orig : integerRect X_orig p.d one ∈ theory M x :=
    ipra_fact [ord, iz₂_p] => integer_mul (OrderProgram.basis_data (p := p) ord).andE₁ iz₂_p
  have hnmZ₂_p : (norm p.enlarged.E p.d Z₂ ≐ s₁ * s₂) ∈ theory M x := by
    rw [← hE, ← hd]; exact hnmZ₂
  have hnm_orig : (norm p.E p.d X_orig ≐ s₁ * (pw p.denom p.d * s₂)) ∈ theory M x :=
    ipra_fact [ord, iz₂_p, hnmZ₂_p] =>
      (OrderProgram.basis_norm (p := p) Z₂ ord iz₂_p).eqTrans
        ((congrMul (.eqRefl (pw p.denom p.d)) hnmZ₂_p).eqTrans (by ipra_ring))
  have hq_orig_pos : le one (pw p.denom p.d * s₂) ∈ theory M x :=
    ipra_fact [hdenom, hs₂_pos] => Common.one_le_mul _ _ (pw_one_le hdenom p.d) hs₂_pos
  have hcop_orig : (gcd s₁ (pw p.denom p.d * s₂) ≐ one) ∈ theory M x :=
    ipra_fact [hcop_denom_s₁, hcop_s₁_s₂] =>
      coprime_mul_right (coprime_pow_right (Gcd.coprime_symm hcop_denom_s₁) p.d) hcop_s₁_s₂
  have ok_orig : good s₁ (norm p.E p.d X_orig) ∈ theory M x :=
    ipra_fact [hs₁_pos, hq_orig_pos, hnm_orig, hcop_orig] =>
      good_of_split hs₁_pos hq_orig_pos hnm_orig hcop_orig
  have hι_orig : matEq (embedEnlarged p.basis p.d p.denom X_orig)
      (scaleMat (natCode p.denom) Z₂ b.d one) b.d one ∈ theory M x := by
    rw [hd]; exact embedEnlarged_basis_mul ord iz₂_p
  have iι_orig : integerRect (embedEnlarged p.basis p.d p.denom X_orig) b.d one ∈ theory M x := by
    rw [hd]; exact (embedEnlarged_spec ord iX_orig).1
  have hsc_res := coprimeNormClass_scale_coprime ord_en hZ₂_in.integral okZ₂ hdenom
    (ipra_fact [hcop_denom_s₁] => Gcd.coprime_symm hcop_denom_s₁)
  have hok_ι : good s₁ (norm b.E b.d (embedEnlarged p.basis p.d p.denom X_orig)) ∈ theory M x :=
    ipra_fact [hn := embedEnlarged_norm ord iX_orig, ok_orig] =>
      by rw [hE, hd]; exact good_congr_right hn.eqSymm ok_orig
  have hcls_ι : (coprimeNormClass b.E b.e b.d b.D s₁
      (embedEnlarged p.basis p.d p.denom X_orig) ≐
      coprimeNormClass b.E b.e b.d b.D s₁ (scaleMat (natCode p.denom) Z₂ b.d one)) ∈ theory M x :=
    coprimeNormClass_congr_matEq ord_en iι_orig hok_ι
      (ipra_fact [iz := hZ₂_in.integral] => integer_scale p.denom iz) hι_orig
  have hfinal_cls := ipra_fact [hcls_ι, h2 := hsc_res.2, hclsZ₂] =>
    hcls_ι.eqTrans (h2.eqTrans hclsZ₂)
  exact ⟨s₁, X_orig, iX_orig, ok_orig, iX_orig, ok_orig,
    ipra_fact [hl := b.label_congr hfinal_cls, hl_tgt] => hl.eqTrans hl_tgt⟩

/-- Any `ClassImage` `b` on `(traceToOrderProgram A c).enlarged` equipped with
`ClassPresentations` and `ProductCongruence` gives a `TraceOrder.representedQuotient` of size
`b.card` on `A`. -/
theorem TraceOrder.representedQuotient_of_enlargedClassImage
    (A : TraceOrder 1) (c : PTm 1)
    (hidx : Supported (theory M x) (fun Γ => IndexData Γ A c))
    (b : ClassImage)
    (hE : b.E = (traceToOrderProgram A c).enlarged.E)
    (he : b.e = (traceToOrderProgram A c).enlarged.e)
    (hd : b.d = (traceToOrderProgram A c).d)
    (hD : b.D = (traceToOrderProgram A c).enlarged.D)
    (pres : ClassPresentations M x b.E b.e b.d b.D k)
    (cong : b.ProductCongruence M x k) :
    A.representedQuotient c b.card M x := by
  let p := traceToOrderProgram A c
  let C := capacity A.dim c
  obtain ⟨Γ, uses, data⟩ := hidx.obtain_context
  have ord : orderData p.E p.e p.d p.D ∈ theory M x := traceToOrderProgram_mem_orderData hidx
  have ord_en : orderData b.E b.e b.d b.D ∈ theory M x := by
    rw [hE, he, hd, hD]
    exact ipra_fact [ord] => OrderProgram.enlarged_data (p := p) ord
  have red : ReductionAt M x p.E p.e p.d C c := data.reduction_at uses
  have labels := OrderProgram.enlarged_pairLabels hE he hd hD ord pres cong red
  have hbound : boundedInto (enlargedPairReader p b C) (A.indexCount c) b.card (var 0)
      ∈ theory M x := by
    refine (LeanProofs.IPRA.Foundations.GeneratedModels.TermHull.bounded_iff M x _ ?_ (A.indexCount c)).mpr ?_
    · simp only [enlargedPairReader, lt, le, Fm.QF]
    · intro a _
      obtain ⟨ix, gc⟩ := red.prepared a
      have ok : good (accepted p.E p.d C a) (norm p.E p.d (element p.E p.e p.d C a))
          ∈ theory M x := ipra_fact [gc] => gc.andE₁
      have iι : integerRect (embedEnlarged p.basis p.d p.denom (element p.E p.e p.d C a))
          b.d one ∈ theory M x := by
        rw [hd]; exact (embedEnlarged_spec ord ix).1
      have okι : good (accepted p.E p.d C a)
          (norm b.E b.d (embedEnlarged p.basis p.d p.denom (element p.E p.e p.d C a)))
          ∈ theory M x := by
        rw [hE, hd]
        exact ipra_fact [hn := embedEnlarged_norm ord ix, ok] => good_congr_right hn.eqSymm ok
      have act := coprimeNormClass_active ord_en iι okι
      have hlt := ipra_fact [ord_en, act] => ClassImage.label_lt ord_en act
      simpa only [Fm.subst_imp, subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift, enlargedPairReader_at] using hlt
  have hcomp := cong.completion ord_en pres
  exact ⟨enlargedPairReader p b C, b.completionOp k, var 0, enlargedPairRelation p b M x,
    labels, hbound, hcomp, fun i hi => OrderProgram.enlarged_represented_at hE he hd hD ord hi⟩

/-- Direct corollary: `b.card ∣ A.indexOrder c` in `theory M x`. -/
theorem TraceOrder.dvd_indexOrder_of_enlargedClassImage
    (A : TraceOrder 1) (c : PTm 1)
    (hidx : Supported (theory M x) (fun Γ => IndexData Γ A c))
    (b : ClassImage)
    (hE : b.E = (traceToOrderProgram A c).enlarged.E)
    (he : b.e = (traceToOrderProgram A c).enlarged.e)
    (hd : b.d = (traceToOrderProgram A c).d)
    (hD : b.D = (traceToOrderProgram A c).enlarged.D)
    (pres : ClassPresentations M x b.E b.e b.d b.D k)
    (cong : b.ProductCongruence M x k) :
    dvd b.card (A.indexOrder c) ∈ theory M x := by
  obtain ⟨Γ, uses, data⟩ := hidx.obtain_context
  exact data.represented_dvd uses
    (TraceOrder.representedQuotient_of_enlargedClassImage A c hidx b hE he hd hD pres cong)

end EnlargedOrderPullbackAndTraceRepresentedQuotient

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
