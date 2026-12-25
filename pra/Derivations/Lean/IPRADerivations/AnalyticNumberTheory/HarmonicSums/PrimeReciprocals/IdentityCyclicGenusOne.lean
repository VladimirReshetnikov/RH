import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ImaginaryGenusPrincipalSplitUpper
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.QuadraticSelfSelectedProjectionBounds

/-! # Identity cyclic inclusion, general Chebotarev genus-1 theorem, and Gauss's single-genus theorem for `𝒪_{-d}` (`d + 1 = 4c`)

Places three general theorems outside `GRH/` with zero direct or transitive `GRH/` imports:

1. **Section 1 (Identity `CyclicInclusion` & general genus-1 theorem)**:
   - `cyclicInclusion_id`: every valid `OrderProgram` carries a trivial `n = 1`
     `CyclicInclusion` with `S = P = I = identityMat p.d`.
   - `transportMatrix_id_eq`: `transportMatrix p p (identityMat p.d)` equals
     `identityMat p.d`.
   - `contractedIdeal_id_classIndex_eq`: contracting any full ideal along the
     identity inclusion preserves its `classIndex`.
   - `orderProgram_tagImage_card_eq_one_of_primeKernel_zero`: if every degree-1
     prime kernel above `2 + B` maps to label `zero`, then `(p.enlarged.tagImage F G).card = 1`
     and **every** active class shares the principal tag pair `(F, G)`.
   - `orderProgram_zeroLabel_euler_sandwich_one`: exact linear (exponent-`1`)
     two-sided Dedekind-zeta Euler sandwich on `upperTable` for every `L ≥ 1`.

2. **Section 2 (Gaussian integers `ℤ[i]`)**:
   - `binaryZero_tagImage_card_eq_one_and_all_modFour_one`
   - `binaryZero_zeroLabel_euler_sandwich_one`

3. **Section 3 (Imaginary quadratic maximal overorders `𝒪_{-d}`, `prime d`, `d + 1 = 4c`)**:
   - `quadratic_tagImage_card_eq_one`: upgrades `quadratic_tagImage_card_le_two` to
     exact equality `one`, independent of class number `h(-d)`.
   - `quadratic_all_active_legendre_one`: Gauss's single-genus theorem in embedded
     iPRA — every active ideal class of `𝒪_{-d}` has Legendre norm tag `rb d · = 1`.
   - `quadratic_zeroLabel_euler_sandwich_one`: exact linear (exponent-`1`) two-sided
     Dedekind-zeta Euler sandwich on `upperTable` for every `L ≥ 1`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalCosetCode
  (columnsIn columnsIn_iff columns_of_factor latticeMem latticeMem_congr subst_latticeMem weight_id)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (power power_succ power_zero)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (projection)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect integer_identity integer_mul)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalLatticeBox (integer_column)
open LeanProofs.IPRA.Analysis.RationalLatticePreimage (preimage_mem_iff)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_refl matEq_symm matEq_trans matMul matMul_congr_left
   matMul_congr_right matMul_id_left matMul_id_right subst_identityMat subst_matEq subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat scaleMat_congr_matEq scaleMat_mul_left)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_congr)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (colOfMat regRep regRep_congr_matEq subst_regRep subst_stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.DiophantineNumberTheory.PairProduct (sqB)
open LeanProofs.IPRA.Foundations.BoundedReflection (ex_cases ex_intro one_ne_zero)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.WeightedSelection (denominator weight)

-- ============================================================================
-- Section 1: Identity `CyclicInclusion` (`n = one`) & general genus-1 theorem
-- ============================================================================

section IdentityCyclicGenusOne

private theorem enlarged_d_eq_ic (r : OrderProgram) : r.enlarged.d = r.d := rfl

private theorem preservesAction_id_prf {Γ : List (Fm PTm 1)} (p : OrderProgram) (X : PTm 1) :
    Γ ⊢[PRAAx] preservesAction p p (identityMat p.d) X := by
  unfold preservesAction
  exact matEq_trans (matMul_id_right _ p.d p.d)
    (matEq_trans (regRep_congr_matEq (E := p.E) (matMul_id_left X p.d one))
      (matEq_symm (matMul_id_left _ p.d p.d)))

private theorem respects_id_prf {Γ : List (Fm PTm 1)} (E d : PTm 1) :
    Γ ⊢[PRAAx] RationalCyclicProduct.respects E (identityMat d) d := by
  unfold RationalCyclicProduct.respects
  ipra_enter [_hj] using [subst_matEq, subst_matMul, subst_regRep, subst_stdCol,
    subst_identityMat]
  exact matEq_trans (matMul_id_right _ _ _)
    (matEq_trans (regRep_congr_matEq (matMul_id_left _ _ one))
      (matEq_symm (matMul_id_left _ _ _)))

private theorem unitalTransport_id {M : PRAModel} {x : M.V} {p : OrderProgram}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    UnitalTransport M x p p (identityMat p.d) :=
  ⟨ord, ord,
    of_derivation .nil (integer_identity p.d),
    of_derivation .nil (matMul_id_left p.e p.d one)⟩

/-- Every valid `OrderProgram` carries an identity `CyclicInclusion` with period `one`. -/
theorem cyclicInclusion_id {M : PRAModel} {x : M.V} {p : OrderProgram}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    CyclicInclusion M x p p (identityMat p.d) (identityMat p.d) (identityMat p.d) one := by
  have tid := unitalTransport_id ord
  refine ⟨⟨tid, tid, of_derivation .nil (le_refl one),
    of_derivation .nil (one_mul p.d).eqSymm,
    of_derivation .nil (respects_id_prf p.E p.d),
    (by
      ipra_derive []
      ipra_rw [power_succ (identityMat p.d) p.d zero, power_zero (identityMat p.d) p.d]
        using [subst_matEq, subst_matMul]
      exact matMul_id_left (identityMat p.d) p.d p.d),
    fun {X} _ _ => of_derivation .nil (preservesAction_id_prf p X),
    fun {X} _ _ => by
      ipra_derive []
      have hnc : ([] : List (Fm PTm 1)) ⊢[PRAAx]
          norm p.E p.d X ≐ norm p.E p.d (matMul (identityMat p.d) X p.d p.d one) :=
        norm_congr p.E (matEq_symm (matMul_id_left X p.d one))
      exact hnc.eqTrans (pw_one _).eqSymm⟩,
    tid,
    fun X => of_derivation .nil (preservesAction_id_prf p X),
    fun {X} _ _ => of_derivation .nil
      (matEq_trans (matMul_id_left (matMul (identityMat p.d) X p.d p.d one) p.d one)
        (matMul_id_left X p.d one))⟩

/-- `transportMatrix p p (identityMat p.d)` equals `identityMat p.d` entrywise. -/
theorem transportMatrix_id_eq {M : PRAModel} {x : M.V} {p : OrderProgram}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    matEq (transportMatrix p p (identityMat p.d)) (identityMat p.d) p.d p.d ∈ theory M x := by
  have tid := unitalTransport_id ord
  have hlaw : ∀ X, preservesAction p p (identityMat p.d) X ∈ theory M x :=
    fun X => of_derivation .nil (preservesAction_id_prf p X)
  have heq_num := (tid.matrix hlaw).2.1
  ipra_derive [ord, heq_num]
  let I := identityMat p.d
  let G := p.basis
  let V := transportMatrix p p I
  let den := transportDen p p
  have hb := OrderProgram.basis_data (p := p) ord
  have htb := transport_basis (q := p) p I ord
  have hL : _ ⊢[PRAAx] matEq (matMul G (transportNum p p I) p.d p.d p.d)
      (matMul G (scaleMat (natCode den) I p.d p.d) p.d p.d p.d) p.d p.d :=
    matEq_trans htb
      (matEq_trans
        (scaleMat_congr_matEq (RationalDivision.rationalEq_refl _) (matMul_id_left G p.d p.d))
        (matEq_trans (nat_scale_congr G p.d p.d (mul_comm p.denom (RationalIntegralAdjugate.weight G p.d)))
          (matEq_trans
            (scaleMat_congr_matEq (RationalDivision.rationalEq_refl _) (matEq_symm (matMul_id_right G p.d p.d)))
            (matEq_symm (scaleMat_mul_left (natCode den) G I p.d p.d p.d)))))
  have hnum_id : _ ⊢[PRAAx] matEq (transportNum p p I) (scaleMat (natCode den) I p.d p.d) p.d p.d :=
    RationalKernelProduct.cancel_left hb.andE₂.andE₁ hL
  have hsc : _ ⊢[PRAAx] matEq (scaleMat (natCode den) V p.d p.d)
      (scaleMat (natCode den) I p.d p.d) p.d p.d :=
    matEq_trans (matEq_symm heq_num) hnum_id
  exact RationalLevelBasis.cancel_scale (transport_positive p ord) hsc

/-- Contracting any full ideal of `p.enlarged` along the identity inclusion preserves its `classIndex`. -/
theorem contractedIdeal_id_classIndex_eq {M : PRAModel} {x : M.V} {p : OrderProgram} {K : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hK : fullIdeal p.enlarged.E K p.enlarged.d ∈ theory M x) :
    (classIndex p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D
        (contractedIdeal p p (identityMat p.d) K) ≐
     classIndex p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D K) ∈ theory M x := by
  have hord_e := (OrderProgram.enlarged_maximal (p := p) ord).data
  have hKd : fullIdeal p.enlarged.E K p.d ∈ theory M x :=
    (congrArg (fun d₀ => fullIdeal p.enlarged.E K d₀ ∈ theory M x) (enlarged_d_eq_ic p)).mp hK
  have hJd : fullIdeal p.enlarged.E (contractedIdeal p p (identityMat p.d) K) p.d ∈ theory M x :=
    (cyclicInclusion_id ord).contracted hKd
  have hVid := transportMatrix_id_eq ord
  have hV_int := ((unitalTransport_id ord).matrix
    (fun Z => of_derivation .nil (preservesAction_id_prf p Z))).1
  have hK_mem : ∀ X, integerRect X p.d one ∈ theory M x →
      (latticeMem (contractedIdeal p p (identityMat p.d) K) p.d X ∈ theory M x ↔
       latticeMem K p.d X ∈ theory M x) := by
    intro X iX
    have hpm := ipra_fact [op := hord_e, iv := hV_int, b := hKd, ix := iX] =>
      preimage_mem_iff iv b.andE₁ b.andE₂.andE₁
        op.andE₂.andE₂.andE₂.andE₂ op.andE₂.andE₂.andE₂.andE₂ ix
    have hmul_eq : matEq (matMul (transportMatrix p p (identityMat p.d)) X p.d p.d one) X p.d one
        ∈ theory M x :=
      ipra_fact [hVid] => matEq_trans (matMul_congr_left X p.d p.d one hVid) (matMul_id_left X p.d one)
    have hmem_iff : latticeMem K p.d (matMul (transportMatrix p p (identityMat p.d)) X p.d p.d one)
        ∈ theory M x ↔ latticeMem K p.d X ∈ theory M x := by
      constructor <;> intro hm
      · exact ipra_fact [op := hord_e, b := hKd, iv := hV_int, ix := iX, eq := hmul_eq, hm] =>
          latticeMem_congr b.andE₁ b.andE₂.andE₁ op.andE₂.andE₂.andE₂.andE₂
            (integer_mul iv ix) ix eq hm
      · exact ipra_fact [op := hord_e, b := hKd, iv := hV_int, ix := iX, eq := hmul_eq, hm] =>
          latticeMem_congr b.andE₁ b.andE₂.andE₁ op.andE₂.andE₂.andE₂.andE₂
            ix (integer_mul iv ix) (matEq_symm eq) hm
    exact (Foundations.GeneratedModels.mem_iff_iff.mp hpm).trans hmem_iff
  have hKK : columnsIn K K p.d p.d ∈ theory M x :=
    ipra_fact [op := hord_e, b := hKd] =>
      columns_of_factor b.andE₁ b.andE₂.andE₁ op.andE₂.andE₂.andE₂.andE₂
        b.andE₁ (integer_identity p.d) (matMul_id_right K p.d p.d)
  have hJJ : columnsIn (contractedIdeal p p (identityMat p.d) K)
      (contractedIdeal p p (identityMat p.d) K) p.d p.d ∈ theory M x :=
    ipra_fact [op := hord_e, b := hJd] =>
      columns_of_factor b.andE₁ b.andE₂.andE₁ op.andE₂.andE₂.andE₂.andE₂
        b.andE₁ (integer_identity p.d) (matMul_id_right _ p.d p.d)
  have hJK : columnsIn (contractedIdeal p p (identityMat p.d) K) K p.d p.d ∈ theory M x :=
    columnsIn_iff.mpr fun j hj =>
      (hK_mem _ (ipra_fact [hKd, hj] => integer_column hKd.andE₁ hj)).mpr
        (columnsIn_iff.mp hKK j hj)
  have hKJ : columnsIn K (contractedIdeal p p (identityMat p.d) K) p.d p.d ∈ theory M x :=
    columnsIn_iff.mpr fun j hj =>
      (hK_mem _ (ipra_fact [hJd, hj] => integer_column hJd.andE₁ hj)).mp
        (columnsIn_iff.mp hJJ j hj)
  exact classIndex_eq_of_mutual_columns hord_e hJd hKd hJK hKJ

/-- **General Chebotarev Genus-1 Theorem**: if every degree-1 prime kernel of
`p.enlarged` over a prime `m ≥ 2 + B` maps to label `zero` in `p.enlarged.tagImage F G`,
then `(p.enlarged.tagImage F G).card = 1` and every active class carries the principal
tag pair `(F, G)`. -/
theorem orderProgram_tagImage_card_eq_one_of_primeKernel_zero
    {M : PRAModel} {x : M.V} {p : OrderProgram} {k_p B : PTm 1} {F G : PTm 2}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p)
    (cong : (p.enlarged.tagImage F G).ProductCongruence M x k_p)
    (hzero : ∀ {T W' R' m H' A' U' L' : PTm 1},
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      kernelPair p.enlarged.E p.enlarged.e p.enlarged.d T W' R' m H' A' U' L' ∈ theory M x →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B) m ∈ theory M x →
      let c_img := p.enlarged.tagImage F G
      (c_img.label (c_img.shifted T m c_img.principal) ≐ zero) ∈ theory M x) :
    let c_img := p.enlarged.tagImage F G
    (c_img.card ≐ one) ∈ theory M x ∧
    (∀ {a : PTm 1}, p.enlarged.Active M x a →
      (c_img.label a ≐ zero) ∈ theory M x ∧
      (inst2 F a (var 0) ≐ inst2 F c_img.principal (var 0)) ∈ theory M x ∧
      (inst2 G a (var 0) ≐ inst2 G c_img.principal (var 0)) ∈ theory M x) := by
  intro c_img
  have hord_e := (OrderProgram.enlarged_maximal (p := p) ord).data
  have hle : le c_img.card one ∈ theory M x :=
    (cyclicInclusion_id ord).tagImage_card_le_of_contracted_zero (B := B)
      (of_derivation .nil (matMul_id_left (identityMat p.d) p.d p.d))
      pres cong (fun hkern hpair hpm hdeg hmod => by
        have hm1 : le one _ ∈ theory M x := ipra_fact [hpm] => le_of_lt hpm.andE₁
        have hK_full : fullIdeal p.enlarged.E
            (idealKernel p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d _ _) p.enlarged.d
            ∈ theory M x :=
          ipra_fact [hord_e, it := hkern.integral, hm1] =>
            kernel_full hord_e (order_ideal hord_e) it hm1
        have hcid := contractedIdeal_id_classIndex_eq ord hK_full
        have hsh_eq := ipra_fact [hord_e, it := hkern.integral, hm1] =>
          kernel_on_class hord_e (order_ideal hord_e) it hm1
        have h0 := hzero hkern hpair hpm hdeg hmod
        have h1 := c_img.label_congr (ipra_fact [hcid, hsh_eq] => hcid.eqTrans hsh_eq.eqSymm)
        exact ipra_fact [h1, h0] => h1.eqTrans h0)
  have hge : le one c_img.card ∈ theory M x := ipra_fact [hord_e] => ClassImage.card_pos (b := c_img) hord_e
  have hcard1 : (c_img.card ≐ one) ∈ theory M x := ipra_fact [hle, hge] => le_antisymm hle hge
  refine ⟨hcard1, fun {a} ha => ?_⟩
  have hlt1 : lt (c_img.label a) one ∈ theory M x :=
    ipra_fact [h := ClassImage.in_range (d := c_img) hord_e ha, hcard1] => lt_congr (.eqRefl _) hcard1 h
  have hlab0 : (c_img.label a ≐ zero) ∈ theory M x :=
    ipra_fact [hlt1] => le_antisymm ((succ_monus_succ _ zero).eqSymm.eqTrans hlt1) (zero_le _)
  have hp_act : p.enlarged.Active M x c_img.principal := ClassImage.principal_live (b := c_img) hord_e
  have hprinc : (c_img.label c_img.principal ≐ zero) ∈ theory M x :=
    ipra_fact [hord_e] => ClassImage.label_principal (b := c_img) hord_e
  have heq_lab : (c_img.label a ≐ c_img.label c_img.principal) ∈ theory M x :=
    ipra_fact [hlab0, hprinc] => hlab0.eqTrans hprinc.eqSymm
  obtain ⟨hF, hG⟩ := (ClassImage.equal_tags (b := c_img) hord_e ha hp_act).mp heq_lab
  exact ⟨hlab0, hF, hG⟩

/-- Exact linear (exponent-`one`) two-sided Dedekind-zeta Euler sandwich on
`upperTable` for any `OrderProgram` satisfying the genus-1 prime-kernel hypothesis. -/
theorem orderProgram_zeroLabel_euler_sandwich_one
    {M : PRAModel} {x : M.V} {p : OrderProgram} {k_p B L : PTm 1} {F G : PTm 2}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p)
    (cong : (p.enlarged.tagImage F G).ProductCongruence M x k_p)
    (hL : le one L ∈ theory M x)
    (hzero : ∀ {T W' R' m H' A' U' L' : PTm 1},
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      kernelPair p.enlarged.E p.enlarged.e p.enlarged.d T W' R' m H' A' U' L' ∈ theory M x →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B) m ∈ theory M x →
      let c_img := p.enlarged.tagImage F G
      (c_img.label (c_img.shifted T m c_img.principal) ≐ zero) ∈ theory M x) :
    let qE := p.enlarged
    let c_img := qE.tagImage F G
    let H := pw two L
    let b := upperTable qE.E qE.e qE.d qE.D c_img.card L
    let g := (b.orderedRows H).degreeTail
    let N := b.orderedCount H one
    let W₀ := zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners
    le (L * denominator g N (var 0))
       (lowerCoefficient qE.e qE.d qE.D B * weight g W₀ N (var 0)) ∈ theory M x ∧
    le (weight g W₀ N (var 0))
       (upperCoefficient qE.e qE.d qE.D c_img.card * L * denominator g N (var 0))
      ∈ theory M x := by
  intro qE c_img H b g N W₀
  have hmax := OrderProgram.enlarged_maximal (p := p) ord
  have hcard1 := (orderProgram_tagImage_card_eq_one_of_primeKernel_zero ord pres cong hzero).1
  let a := lowerTable qE.E qE.e qE.d qE.D H
  have hkeep : ∀ t, lt t (a.orderedCount a.v one) ∈ theory M x →
      le (two + B) ((a.orderedRows a.v).modulus t) ∈ theory M x →
      Foundations.WeightedSelection.selected M x (modulusFilter B (a.orderedRows a.v)) t (var 0) := by
    intro t _ hmod
    unfold Foundations.WeightedSelection.selected modulusFilter
    simp only [inst2, PTm.subst_monus, subst_inst1, Syn.subst_var,
      Matrix.cons_val_one, Matrix.cons_val_zero, inst1_var]
    exact hmod
  have lo := OrderProgram.euler_lower (p := p) (L := L) (B := B)
    (V := modulusFilter B (a.orderedRows a.v)) ord hkeep
  have proj := cyclicInclusion_projects_at_cutoff (cyclicInclusion_id ord) (B := B) (L := L)
    (of_derivation .nil (matMul_id_left (identityMat p.d) p.d p.d))
    pres cong (fun hkern hpair hpm hdeg hmod => by
      have hm1 : le one _ ∈ theory M x := ipra_fact [hpm] => le_of_lt hpm.andE₁
      have hK_full : fullIdeal qE.E
          (idealKernel qE.E (identityMat qE.d) qE.d _ _) qE.d ∈ theory M x :=
        ipra_fact [o := hmax.data, it := hkern.integral, hm1] =>
          kernel_full o (order_ideal o) it hm1
      have hcid := contractedIdeal_id_classIndex_eq ord hK_full
      have hsh_eq := ipra_fact [o := hmax.data, it := hkern.integral, hm1] =>
        kernel_on_class o (order_ideal o) it hm1
      have h0 := hzero hkern hpair hpm hdeg hmod
      have h1 := c_img.label_congr (ipra_fact [hcid, hsh_eq] => hcid.eqTrans hsh_eq.eqSymm)
      exact ipra_fact [h1, h0] => h1.eqTrans h0)
  have lo_lin : le (L * denominator g N (var 0))
      (lowerCoefficient qE.e qE.d qE.D B * weight g W₀ N (var 0)) ∈ theory M x :=
    ipra_fact [h := proj.lower lo] =>
      le_congr (congrMul (.eqRefl L) (pw_one _))
        (congrMul (.eqRefl _) (pw_one _)) h
  have law := cong.laws hmax.data pres
  have hideal : fullIdeal b.E b.A b.d ∈ theory M x :=
    ipra_fact [o := hmax.data] => order_ideal o
  have hcap := (euler_capacity (M := M) (x := x) qE.E qE.e qE.d qE.D
    (identityMat qE.d) c_img.card L (classSurfaceCost qE.e qE.d qE.D)).1
  have hmb := maximal_of_all (b := b) hmax.test
  have factors := ordered_product_tags (b := b) (B := H) (F := F) (G := G) (W := W₀)
    hmax.data hideal hcap hmb pres cong
    (fun t _ _ hsel => (selected_zeroLabelFilter_iff_public (b.tagImage F G) (b.orderedRows H).withPartners t).mp hsel)
  have hi_raw := OrderProgram.euler_tags (p := p) (L := L) (F := F) (G := G) (W := W₀)
    ord hL law factors
  have hi_lin : le (weight g W₀ N (var 0))
      (upperCoefficient qE.e qE.d qE.D c_img.card * L * denominator g N (var 0)) ∈ theory M x :=
    ipra_fact [hi_raw, hcard1] =>
      le_congr ((congrAp2 powF hcard1 (.eqRefl _)).eqTrans (pw_one _))
        (congrMul (.eqRefl _) ((congrAp2 powF hcard1 (.eqRefl _)).eqTrans (pw_one _)))
        hi_raw
  exact ⟨lo_lin, hi_lin⟩

end IdentityCyclicGenusOne

-- ============================================================================
-- Section 2: Gaussian integers `ℤ[i]` (`card = 1`, all classes `mod 4 = 1`)
-- ============================================================================

section GaussianGenusOne

private theorem pw_two_two_ic {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] pw two (succ (succ zero)) ≐ two * two :=
  (pw_succ two (succ zero)).eqTrans
    (congrMul ((pw_succ two zero).eqTrans
      ((congrMul (pw_zero two) (.eqRefl two)).eqTrans (one_mul two))) (.eqRefl two))

private theorem inst2_modFourTag_ic (u : PTm 1) :
    inst2 modFourTag u (var 0) = rem u (two * two) := by
  simp only [modFourTag, inst2, rem, subst_ap2, Syn.subst_var, Matrix.cons_val_zero,
    PTm.subst_mul, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem binaryZero_hzero {M : PRAModel} {x : M.V} :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    let k := (two * two) * classDenominator p.d p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e p.d p.enlarged.D k modFourTag
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    ∀ {T W' R' m H' A' U' L' : PTm 1},
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      kernelPair p.enlarged.E p.enlarged.e p.enlarged.d T W' R' m H' A' U' L' ∈ theory M x →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + one) m ∈ theory M x →
      let c_img := p.enlarged.tagImage F G
      (c_img.label (c_img.shifted T m c_img.principal) ≐ zero) ∈ theory M x := by
  intro B₀ p k ν F G T W' R' m H' A' U' L' hkern hpair hpm hdeg hm_ge
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := of_derivation .nil binaryZero_orderData
  have hgt2m : lt two m ∈ theory M x := by
    ipra_derive [hm_ge]; exact lt_of_lt_of_le (le_of_eq_add (d := zero) (by ipra_ring)) hm_ge
  have hp2 : prime two ∈ theory M x := of_derivation .nil AnalyticNumberTheory.PhiLower.prime_two
  have hpow := rem_eq_one_of_primePowWitness p hord hpm hkern hdeg hp2 hgt2m
    (Supported.pure fun _ => PrimePowWitness.binary zero)
  have hmod4 : (rem m (two * two) ≐ one) ∈ theory M x :=
    ipra_fact [hpow] => (congrAp2 remF (.eqRefl m) pw_two_two_ic).eqSymm.eqTrans hpow
  have hpdeg : prime (kernelDegree p.enlarged.E (identityMat p.d) p.d T m) ∈ theory M x := by
    ipra_derive [hpm, hdeg]; exact AnalyticNumberTheory.Valuation.prime_congr hdeg.eqSymm hpm
  have hmod4deg : (rem (kernelDegree p.enlarged.E (identityMat p.d) p.d T m) (two * two) ≐ one)
      ∈ theory M x := by
    ipra_derive [hmod4, hdeg]; exact (congrAp2 remF hdeg (.eqRefl (two * two))).eqTrans hmod4
  exact binaryZero_prime_kernel_zero M x hpair hpdeg hmod4deg

/-- On the maximal overorder of `ℤ[i]`, the joint `modFourTag × normReader` image has
exact cardinality `one` and every active class has `modFourTag = 1`. -/
theorem binaryZero_tagImage_card_eq_one_and_all_modFour_one {M : PRAModel} {x : M.V} :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    let k := (two * two) * classDenominator p.d p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e p.d p.enlarged.D k modFourTag
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    ((p.enlarged.tagImage F G).card ≐ one) ∈ theory M x ∧
    (∀ {a : PTm 1}, p.enlarged.Active M x a → (inst2 F a (var 0) ≐ one) ∈ theory M x) := by
  intro B₀ p k ν F G
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := of_derivation .nil binaryZero_orderData
  have hord_e := (OrderProgram.enlarged_maximal (p := p) hord).data
  have h4pos : le one (two * two) ∈ theory M x := of_derivation .nil pos_four_ig
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord h4pos
  have cong : (p.enlarged.tagImage F G).ProductCongruence M x k :=
    binaryZero_auto_normTags_productCongruence M x
  obtain ⟨hcard, hall⟩ :=
    orderProgram_tagImage_card_eq_one_of_primeKernel_zero (B := one) hord pres cong binaryZero_hzero
  have h4k : dvd (two * two) k ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := classDenominator p.d p.enlarged.D) (.eqRefl _))
  have t := binaryZero_enlarged_normTag_at_dim M x
  have hid_full := ipra_fact [hord_e] => order_ideal hord_e
  have hcop1 : (gcd (two * two) (weight (identityMat p.d) p.d) ≐ one) ∈ theory M x := by
    ipra_derive []
    ipra_rw [weight_id p.d] using [Gcd.congrGcd]
    exact coprime_one (two * two)
  have hp1_raw := t.index pres hord_e h4k hid_full hcop1
  have hrem1 : (rem (one : PTm 1) (two * two) ≐ one) ∈ theory M x :=
    of_derivation .nil (Division.div_mod_of_lt (Common.pos_of_one_le pos_four_ig)
      (le_of_eq_add (d := two) (by ipra_ring))).andE₂
  have hF_princ : (inst2 F (p.enlarged.tagImage F G).principal (var 0) ≐ one) ∈ theory M x := by
    rw [inst2_modFourTag_ic] at hp1_raw
    exact ipra_fact [hp1_raw, hrem1] =>
      hp1_raw.eqTrans ((congrAp2 remF (weight_id p.d) (.eqRefl _)).eqTrans hrem1)
  exact ⟨hcard, fun {a} ha => ipra_fact [hF := (hall ha).2.1, hF_princ] => hF.eqTrans hF_princ⟩

/-- Exact linear (exponent-`one`) two-sided Dedekind-zeta Euler sandwich on
`upperTable` of `ℤ[i]` for every `L ≥ 1`. -/
theorem binaryZero_zeroLabel_euler_sandwich_one {M : PRAModel} {x : M.V} {L : PTm 1}
    (hL : le one L ∈ theory M x) :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    let k := (two * two) * classDenominator p.d p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e p.d p.enlarged.D k modFourTag
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    let c_img := p.enlarged.tagImage F G
    let H := pw two L
    let b := upperTable p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D c_img.card L
    let g := (b.orderedRows H).degreeTail
    let N := b.orderedCount H one
    let W₀ := zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners
    le (L * denominator g N (var 0))
       (lowerCoefficient p.enlarged.e p.enlarged.d p.enlarged.D one * weight g W₀ N (var 0))
      ∈ theory M x ∧
    le (weight g W₀ N (var 0))
       (upperCoefficient p.enlarged.e p.enlarged.d p.enlarged.D c_img.card * L * denominator g N (var 0))
      ∈ theory M x := by
  intro B₀ p k ν F G c_img H b g N W₀
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := of_derivation .nil binaryZero_orderData
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord (of_derivation .nil pos_four_ig)
  have cong : c_img.ProductCongruence M x k := binaryZero_auto_normTags_productCongruence M x
  exact orderProgram_zeroLabel_euler_sandwich_one (B := one) hord pres cong hL binaryZero_hzero

end GaussianGenusOne

-- ============================================================================
-- Section 3: Gauss's single-genus theorem for `𝒪_{-d}` (`prime d`, `d + 1 = 4c`)
-- ============================================================================

section ImaginaryQuadraticGenusOne

private theorem congrRb_ic {n : ℕ} {Γ : List (Fm PTm n)} {p p' a a' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] rb p a ≐ rb p' a' := by
  unfold rb Foundations.BoundedReflection.exB Foundations.BoundedReflection.allB
  exact congrMonus (.eqRefl one) (congrAp2 (prodF _) hp (Common.congrPairT hp ha))

private theorem inst2_legendreNormTag_ic (d u : PTm 1) :
    inst2 (legendreNormTag d) u (var 0) = rb d u := by
  have hsub : (fun _ : Fin 1 => (var 0 : PTm 1)) = Syn.var := by
    funext i; rw [Fin.eq_zero i]
  simp [inst2, legendreNormTag, Syn.subst_shift, hsub, Syn.subst_id]

private theorem rb_one_of_prime_ic {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n}
    (hd : Γ ⊢[PRAAx] prime d) :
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

private theorem quadratic_hzero {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    ∀ {T W' R' m H' A' U' L' : PTm 1},
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      kernelPair p.enlarged.E p.enlarged.e p.enlarged.d T W' R' m H' A' U' L' ∈ theory M x →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + d) m ∈ theory M x →
      let c_img := p.enlarged.tagImage F G
      (c_img.label (c_img.shifted T m c_img.principal) ≐ zero) ∈ theory M x := by
  intro p k ν F G T W' R' m H' A' U' L' hkern hpair hpm hdeg hm_ge
  have hodd : (par d ≐ one) ∈ theory M x := by
    ipra_derive [hd, disc]; exact (disc_parities_three hd disc).andE₁
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  have hdm : lt d m ∈ theory M x := by
    ipra_derive [hm_ge]
    exact lt_of_lt_of_le (le_of_eq_add (d := one) (by ipra_ring)) hm_ge
  have hcopm : (gcd d m ≐ one) ∈ theory M x := by
    ipra_derive [hd, hpm, hdm]
    have hp1 := Common.pos_of_one_le (le_of_lt hpm.andE₁)
    have hd1 := Common.pos_of_one_le (le_of_lt hd.andE₁)
    exact DiophantineNumberTheory.Coprime.gcd_comm_one hd1
      (DiophantineNumberTheory.Coprime.gcd_comm_one hp1
        (DiophantineNumberTheory.UnitInvolution.unit_of_lt hpm hd1 hdm))
  have hw : Supported (theory M x) (fun Γ => NegSquareWitness Γ p.E p.e p.d d) :=
    (Supported.fact disc).map fun disc' => NegSquareWitness.quadratic disc'
  have hlegm : (rb d m ≐ one) ∈ theory M x :=
    rb_d_one_of_negSquareWitness p hord hd disc hpm hdm hkern hdeg hw
  have hpdeg : prime (kernelDegree p.enlarged.E (identityMat two) two T m) ∈ theory M x := by
    ipra_derive [hpm, hdeg]; exact AnalyticNumberTheory.Valuation.prime_congr hdeg.eqSymm hpm
  have hcopdeg : (gcd d (kernelDegree p.enlarged.E (identityMat two) two T m) ≐ one) ∈ theory M x := by
    ipra_derive [hcopm, hdeg]; exact (Gcd.congrGcd (.eqRefl d) hdeg).eqTrans hcopm
  have hlegdeg : (rb d (kernelDegree p.enlarged.E (identityMat two) two T m) ≐ one) ∈ theory M x :=
    ipra_fact [hlegm, hdeg] => (congrRb_ic (.eqRefl d) hdeg).eqTrans hlegm
  exact quadratic_prime_kernel_zero M x hd hodd disc hpair hpdeg hcopdeg hlegdeg

/-- Exact cardinality `one` on the joint Legendre-symbol and relative-norm image of
`𝒪_{-d}` (`prime d`, `d + 1 = 4c`), upgrading `quadratic_tagImage_card_le_two`
independently of the class number `h(-d)`. -/
theorem quadratic_tagImage_card_eq_one {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    ((p.enlarged.tagImage F G).card ≐ one) ∈ theory M x := by
  intro p k ν F G
  have hodd : (par d ≐ one) ∈ theory M x := by
    ipra_derive [hd, disc]; exact (disc_parities_three hd disc).andE₁
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  have hdpos : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have cong : (p.enlarged.tagImage F G).ProductCongruence M x k :=
    quadratic_auto_normTags_productCongruence M x hd hodd disc
  exact (orderProgram_tagImage_card_eq_one_of_primeKernel_zero (B := d)
    hord pres cong (quadratic_hzero hd disc)).1

/-- **Gauss's Single-Genus Theorem for `𝒪_{-d}` (`prime d`, `d + 1 = 4c`)**:
every active ideal class of `p.enlarged` has Legendre norm tag `rb d · = 1`. -/
theorem quadratic_all_active_legendre_one {M : PRAModel} {x : M.V} {c d a : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x)
    (ha : (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.Active M x a) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let k := d * classDenominator two p.enlarged.D
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    (inst2 F a (var 0) ≐ one) ∈ theory M x := by
  intro p k F
  let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
    (projection two one) two
  let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
  have hodd : (par d ≐ one) ∈ theory M x := by
    ipra_derive [hd, disc]; exact (disc_parities_three hd disc).andE₁
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  have hord_e := (OrderProgram.enlarged_maximal (p := p) hord).data
  have hdpos : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have cong : (p.enlarged.tagImage F G).ProductCongruence M x k :=
    quadratic_auto_normTags_productCongruence M x hd hodd disc
  have hall := (orderProgram_tagImage_card_eq_one_of_primeKernel_zero (B := d)
    hord pres cong (quadratic_hzero hd disc)).2 ha
  have hdk : dvd d k ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := classDenominator two p.enlarged.D) (.eqRefl _))
  have t := quadratic_enlarged_normTag M x hd hodd disc
  have hid_full := ipra_fact [hord_e] => order_ideal hord_e
  have hcop1 : (gcd d (weight (identityMat two) two) ≐ one) ∈ theory M x := by
    ipra_derive []
    ipra_rw [weight_id two] using [Gcd.congrGcd]
    exact coprime_one d
  have hp1_raw := t.index pres hord_e hdk hid_full hcop1
  have hrb1 : (rb d one ≐ one) ∈ theory M x := ipra_fact [hd] => rb_one_of_prime_ic hd
  have hF_princ : (inst2 F (p.enlarged.tagImage F G).principal (var 0) ≐ one) ∈ theory M x := by
    rw [inst2_legendreNormTag_ic] at hp1_raw
    exact ipra_fact [hp1_raw, hrb1] =>
      hp1_raw.eqTrans ((congrRb_ic (.eqRefl d) (weight_id two)).eqTrans hrb1)
  exact ipra_fact [hF := hall.2.1, hF_princ] => hF.eqTrans hF_princ

/-- Exact linear (exponent-`one`) two-sided Dedekind-zeta Euler sandwich on
`upperTable` of `𝒪_{-d}` (`prime d`, `d + 1 = 4c`) for every `L ≥ 1`. -/
theorem quadratic_zeroLabel_euler_sandwich_one {M : PRAModel} {x : M.V} {c d L : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x)
    (hL : le one L ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    let c_img := p.enlarged.tagImage F G
    let H := pw two L
    let b := upperTable p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D c_img.card L
    let g := (b.orderedRows H).degreeTail
    let N := b.orderedCount H one
    let W₀ := zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners
    le (L * denominator g N (var 0))
       (lowerCoefficient p.enlarged.e p.enlarged.d p.enlarged.D d * weight g W₀ N (var 0))
      ∈ theory M x ∧
    le (weight g W₀ N (var 0))
       (upperCoefficient p.enlarged.e p.enlarged.d p.enlarged.D c_img.card * L * denominator g N (var 0))
      ∈ theory M x := by
  intro p k ν F G c_img H b g N W₀
  have hodd : (par d ≐ one) ∈ theory M x := by
    ipra_derive [hd, disc]; exact (disc_parities_three hd disc).andE₁
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  have hdpos : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have cong : c_img.ProductCongruence M x k :=
    quadratic_auto_normTags_productCongruence M x hd hodd disc
  exact orderProgram_zeroLabel_euler_sandwich_one (B := d) hord pres cong hL (quadratic_hzero hd disc)

end ImaginaryQuadraticGenusOne

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
