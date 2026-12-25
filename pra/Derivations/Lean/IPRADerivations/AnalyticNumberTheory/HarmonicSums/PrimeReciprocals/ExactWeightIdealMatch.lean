import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelColumnsTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPresentationIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationWeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTablePrimeKernelSelection
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderNormPresentation
import IPRADerivations.Core.EuclidLemma

/-! # Exact-weight ideal presentations and prime-weight ordered-row matching

First part of the cyclic-contraction `SelectedProjection` construction:
1. `classIndex_eq_of_sameLattice`, `classIndex_eq_of_mutual_columns`
2. `IdealPresentation.change_modulus`, `IdealPresentation.lower_of_mul`
3. `OrderProgram.enlarged_ideal_at_weight`
4. `primeWeight_ideal_matches_orderedRow`

Placed outside `GRH/` with zero `GRH/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_congr_matEq)
open LeanProofs.IPRA.Analysis.RationalCosetCode
  (columnsIn latticeMem latticeMem_congr sameLattice sameLattice_of_index
   sameLattice_left sameLattice_right sameLattice_symm
   mutual_columns_weight weight_id columns_of_factor)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_refl)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalLevelBasis (cancel_scale)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_refl matEq_symm matEq_trans
   matMul_congr_left matMul_congr_right matMul_id_left)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_one scaleMat_congr_matEq scaleMat_mul_left)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_mul nat_scale_congr)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul regRep regRep_congr_matEq isRatAlg_leftUnit)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA (prime_eq_of_dvd)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

private theorem algMul_right_unit {n : ℕ} {Γ : List (Fm PTm n)} {E e d D X : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D) :
    Γ ⊢[PRAAx] matEq (algMul E d X e) X d one :=
  ipra_chain matEq_trans [
    RationalCoupled.algMul_comm ord.andE₁.andE₁ X e,
    matMul_congr_left X d d one (isRatAlg_leftUnit ord.andE₁.andE₁.andE₁),
    matMul_id_left X d one]

private theorem dvd_congr_right_local {n : ℕ} {Γ : List (Fm PTm n)} {k b₁ b₂ : PTm n}
    (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) (hd : Γ ⊢[PRAAx] dvd k b₁) :
    Γ ⊢[PRAAx] dvd k b₂ :=
  (congrAp2 remF hb.eqSymm (.eqRefl k)).eqTrans hd

/-- Helper: `sameLattice` implies `classIndex` equality on full ideals. -/
theorem classIndex_eq_of_sameLattice
    {M : PRAModel} {x : M.V} {E e d D A B U V : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x)
    (b : fullIdeal E B d ∈ theory M x)
    (h : sameLattice A B d U V ∈ theory M x) :
    (classIndex E e d D A ≐ classIndex E e d D B) ∈ theory M x := by
  have heq : (homothetyBit E e d D A B ≐ one) ∈ theory M x := by
    ipra_derive [ord, a, b, h]
    have alg := ord.andE₁.andE₁.andE₁
    have hd := ord.andE₂.andE₂.andE₂.andE₂
    have e_mul := matEq_trans (matMul_congr_left B d d d (isRatAlg_leftUnit alg))
      (matMul_id_left B d d)
    have span : _ ⊢[PRAAx] sameLattice (multiplied E B d e) (scaleMat (natCode one) A d d) d V U :=
      sameLattice_right (sameLattice_left (sameLattice_symm h) (matEq_symm e_mul))
        (matEq_symm (scaleMat_one A d d))
    exact equivalent_of_span ord a b (le_refl one) (unit_live alg hd) span
  exact ipra_fact [ord, a, b, heq] => classIndex_eq ord a b heq

/-- Mutual `columnsIn` implies `classIndex` equality on full ideals. -/
theorem classIndex_eq_of_mutual_columns
    {M : PRAModel} {x : M.V} {E e d D A B : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x)
    (b : fullIdeal E B d ∈ theory M x)
    (ab : columnsIn A B d d ∈ theory M x)
    (ba : columnsIn B A d d ∈ theory M x) :
    (classIndex E e d D A ≐ classIndex E e d D B) ∈ theory M x := by
  have hw := ipra_fact [a, b, ab, ba] =>
    mutual_columns_weight a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁ ab ba
  have hsame := ipra_fact [a, b, ab, hw] =>
    sameLattice_of_index a.andE₁ a.andE₂.andE₁ b.andE₁ ab hw
  exact classIndex_eq_of_sameLattice ord a b hsame

/-- Transport an `IdealPresentation` across provable equality of moduli `m ≐ m'`. -/
theorem _root_.LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.IdealPresentation.change_modulus
    {M : PRAModel} {x : M.V} {E e d J m m' X Y : PTm 1}
    (heq : (m ≐ m') ∈ theory M x)
    (h : IdealPresentation M x E e d J m m X Y) :
    IdealPresentation M x E e d J m' m' X Y := by
  refine ⟨ipra_fact [hp := h.positive, heq] => le_congr (.eqRefl one) heq hp, ?_, h.member, ?_⟩
  · obtain ⟨G, W, hr⟩ := h.residue
    refine ⟨G, W, ?_⟩
    ipra_derive [heq, hr]
    ipra_rw [heq] at hr using [subst_productResidue]
    exact hr
  · intro Z iz mz
    obtain ⟨U, hl⟩ := h.test iz mz
    refine ⟨U, ?_⟩
    ipra_derive [heq, hl]
    ipra_rw [heq] at hl using [subst_kernelLink]
    exact hl

private theorem int_algMul {n : ℕ} {Γ : List (Fm PTm n)} {E e d D X Y : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] integerRect (algMul E d X Y) d one :=
  integer_product ord.andE₂.andE₁ ix iy

private theorem algMul_scale_right {n : ℕ} {Γ : List (Fm PTm n)}
    (s E d X Y : PTm n) :
    Γ ⊢[PRAAx] matEq (algMul E d X (scaleMat s Y d one)) (scaleMat s (algMul E d X Y) d one) d one :=
  scaleMat_mul_left s (regRep E d X) Y d d one

private theorem algMul_scale_left {n : ℕ} {Γ : List (Fm PTm n)} {E e d D : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D) (s X Y : PTm n) :
    Γ ⊢[PRAAx] matEq (algMul E d (scaleMat s X d one) Y) (scaleMat s (algMul E d X Y) d one) d one :=
  ipra_chain matEq_trans [
    RationalCoupled.algMul_comm ord.andE₁.andE₁ (scaleMat s X d one) Y,
    algMul_scale_right s E d Y X,
    scaleMat_congr_matEq (rationalEq_refl s) (RationalCoupled.algMul_comm ord.andE₁.andE₁ Y X)]

/-- Lower an `IdealPresentation` from modulus `m * c₀` down to exact modulus `m`
whenever `m · e ∈ J`. -/
theorem _root_.LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.IdealPresentation.lower_of_mul
    {M : PRAModel} {x : M.V} {E e d D J m c₀ X Y : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (hm : le one m ∈ theory M x)
    (hc₀ : le one c₀ ∈ theory M x)
    (mem_m : latticeMem J d (scaleMat (natCode m) e d one) ∈ theory M x)
    (h : IdealPresentation M x E e d J (m * c₀) (m * c₀) X Y) :
    ∃ U₀, IdealPresentation M x E e d J m m X U₀ := by
  have ie_m : integerRect (scaleMat (natCode m) e d one) d one ∈ theory M x :=
    ipra_fact [ord] => integer_scale m ord.andE₂.andE₂.andE₁
  obtain ⟨U₀, hlink0⟩ := h.test ie_m mem_m
  have hY_eq : matEq Y (scaleMat (natCode c₀) U₀ d one) d one ∈ theory M x := by
    ipra_derive [ord, hm, hlink0]
    have lhs := ipra_chain matEq_trans [
      algMul_scale_right (natCode m) E d Y e,
      scaleMat_congr_matEq (rationalEq_refl (natCode m)) (algMul_right_unit ord)]
    exact cancel_scale hm (matEq_trans (matEq_symm lhs)
      (matEq_trans hlink0.andE₂.andE₂ (matEq_symm (nat_scale_mul m c₀ U₀ d one))))
  have iU₀ : integerRect U₀ d one ∈ theory M x := ipra_fact [hlink0] => hlink0.andE₂.andE₁
  obtain ⟨G, W, hres⟩ := h.residue
  refine ⟨U₀, hm, ⟨G, scaleMat (natCode c₀) W d one, ?_⟩, h.member, ?_⟩
  · ipra_derive [ord, hc₀, hres, hY_eq, iU₀]
    have ix := hres.andE₁
    have ig := hres.andE₂.andE₂.andE₁
    have iw := hres.andE₂.andE₂.andE₂.andE₁
    have xy := hres.andE₂.andE₂.andE₂.andE₂.andE₁
    have g_err := hres.andE₂.andE₂.andE₂.andE₂.andE₂
    have c_xy : _ ⊢[PRAAx] matEq (algMul E d X U₀) (scaleMat (natCode m) G d one) d one :=
      cancel_scale hc₀ (ipra_chain matEq_trans [
        matEq_symm (algMul_scale_right (natCode c₀) E d X U₀),
        matMul_congr_right (regRep E d X) d d one (matEq_symm hY_eq),
        xy,
        matEq_symm (matEq_trans (nat_scale_mul c₀ m G d one)
          (nat_scale_congr G d one (mul_comm c₀ m)))])
    have g_err' : _ ⊢[PRAAx]
        matEq G (matAdd e (scaleMat (natCode m) (scaleMat (natCode c₀) W d one) d one) d one) d one :=
      matEq_trans g_err (matAdd_congr_matEq (matEq_refl e d one)
        (matEq_symm (nat_scale_mul m c₀ W d one)))
    exact ipra_and [ix, iU₀, ig, integer_scale c₀ iw, c_xy, g_err']
  · intro Z iz mz
    obtain ⟨Uz, hlinkz⟩ := h.test iz mz
    refine ⟨Uz, ?_⟩
    ipra_derive [ord, hc₀, hY_eq, iU₀, iz, hlinkz]
    have iUz := hlinkz.andE₂.andE₁
    have eq_z : _ ⊢[PRAAx] matEq (algMul E d U₀ Z) (scaleMat (natCode m) Uz d one) d one :=
      cancel_scale hc₀ (ipra_chain matEq_trans [
        matEq_symm (algMul_scale_left ord (natCode c₀) U₀ Z),
        matMul_congr_left Z d d one (regRep_congr_matEq (E := E) (matEq_symm hY_eq)),
        hlinkz.andE₂.andE₂,
        matEq_symm (matEq_trans (nat_scale_mul c₀ m Uz d one)
          (nat_scale_congr Uz d one (mul_comm c₀ m)))])
    exact ipra_and [iz, iUz, eq_z]

/-- Every full ideal `J` of `p.enlarged` admits an `IdealPresentation` at its exact weight
`weight J p.d`. -/
theorem _root_.LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram.enlarged_ideal_at_weight
    {M : PRAModel} {x : M.V} (p : OrderProgram) {J : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hJ : fullIdeal p.enlarged.E J p.d ∈ theory M x) :
    let q := p.enlarged
    let w := weight J p.d
    latticeMem J p.d (scaleMat (natCode w) q.e p.d one) ∈ theory M x ∧
      ∃ X Y, IdealPresentation M x q.E q.e p.d J w w X Y := by
  intro q w
  have hord_q : orderData q.E q.e p.d q.D ∈ theory M x :=
    (OrderProgram.enlarged_maximal (p := p) ord).data
  have hw : le one w ∈ theory M x := ipra_fact [hJ] => hJ.andE₂.andE₁
  have hc₀ : le one (classDenominator p.d q.D) ∈ theory M x := by
    ipra_derive []
    exact classDenominator_pos p.d q.D
  have mem_w : latticeMem J p.d (scaleMat (natCode w) q.e p.d one) ∈ theory M x :=
    ipra_fact [hord_q, hJ] => ideal_denominator hord_q hJ (dvd_refl _)
  obtain ⟨_, X, Y, hpres⟩ := OrderProgram.enlarged_ideal (p := p) ord hJ
  obtain ⟨U₀, hlow⟩ := hpres.lower_of_mul hord_q hw hc₀ mem_w
  exact ⟨mem_w, X, U₀, hlow⟩

/-- Any prime-weight full ideal `J` of an order (`weight J d ≐ m`, `prime m`, `m ≤ H ≤ b.v`)
matches an ordered degree-1 row `j < b.orderedCount H one` of an atomic `ClassTable` `b`
with identical modulus, mutual `columnsIn`, and identical `classIndex`. -/
theorem primeWeight_ideal_matches_orderedRow
    {M : PRAModel} {x : M.V} {E e d D Cb vb H J m X U₀ : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (hmb_b : (⟨E, e, d, D, identityMat d, Cb, vb, zero, zero, zero⟩ : ClassTable).MaximalBelow M x)
    (cap_b : le (tableFactor e d D) Cb ∈ theory M x)
    (hJ : fullIdeal E J d ∈ theory M x)
    (hw : (weight J d ≐ m) ∈ theory M x)
    (hpm : prime m ∈ theory M x)
    (hm_le_H : le m H ∈ theory M x)
    (hrange : le H vb ∈ theory M x)
    (mem_m : latticeMem J d (scaleMat (natCode m) e d one) ∈ theory M x)
    (pres : IdealPresentation M x E e d J m m X U₀) :
    let b : ClassTable := ⟨E, e, d, D, identityMat d, Cb, vb, zero, zero, zero⟩
    let br := b.orderedRows H
    ∃ j, lt j (b.orderedCount H one) ∈ theory M x ∧
      (br.modulus j ≐ m) ∈ theory M x ∧
      columnsIn J (idealKernel E (identityMat d) d (br.left j) m) d d ∈ theory M x ∧
      columnsIn (idealKernel E (identityMat d) d (br.left j) m) J d d ∈ theory M x ∧
      (classIndex E e d D J ≐ classIndex E e d D (idealKernel E (identityMat d) d (br.left j) m))
        ∈ theory M x := by
  intro b br
  have hm : le one m ∈ theory M x := pres.positive
  have iU₀ : integerRect U₀ d one ∈ theory M x := pres.integral.2
  let K₀ := idealKernel E (identityMat d) d U₀ m
  have hK₀ : fullIdeal E K₀ d ∈ theory M x :=
    ipra_fact [ord, iU₀, hm] => kernel_full ord (order_ideal ord) iU₀ hm
  have hprod := pres.product ord (ipra_fact [ord] => order_ideal ord) mem_m
  have hunit : InIdeal M x (identityMat d) d e :=
    ⟨ipra_fact [ord] => ord.andE₂.andE₂.andE₁, ipra_fact [ord] => (order_unit ord).andE₁⟩
  have hJK₀ : columnsIn J K₀ d d ∈ theory M x :=
    columns_of_members ord hK₀ (B := J)
      (fun z => (hprod.swap ord).into ord hJ (fun u v => v.left ord hJ u.integral) z)
  have hK₀J : columnsIn K₀ J d d ∈ theory M x :=
    columns_of_members ord hJ (B := K₀) (fun {Z} z =>
      (hprod.mul z hunit).congr ord hprod.full z.integral
        (ipra_fact [ord] => RationalStarAlgebraTraceForm.algCoords_regRep E e d Z ord.andE₁.andE₁.andE₁))
  have hwK₀ : (weight K₀ d ≐ m) ∈ theory M x := by
    have h1 := presentation_weight ord hJ mem_m pres
    have h2 := ipra_fact [ord, iU₀, hm] => order_kernel_weight ord iU₀ hm
    exact ipra_fact [h1, h2, hw] => (h2.eqTrans h1.eqSymm).eqTrans hw
  have hnz_U₀ : latticeMem (RationalBorderScale.border m d) d U₀ ∉ theory M x := by
    intro hmem
    have he_in : latticeMem K₀ d e ∈ theory M x := by
      ipra_derive [ord, hm, iU₀, hmem]
      have ie := ord.andE₂.andE₂.andE₁
      have pb := le_congr (.eqRefl one) (RationalCoprimeResidue.weight_border m d).eqSymm (pw_one_le hm d)
      exact (order_kernel_iff ord hm iU₀ ie).iffMpr
        (latticeMem_congr (integer_scale m (RationalIntegralBlocks.integer_identity d))
          pb ord.andE₂.andE₂.andE₂.andE₂ iU₀ (int_algMul ord iU₀ ie)
          (matEq_symm (algMul_right_unit ord)) hmem)
    have hid_in : columnsIn K₀ (identityMat d) d d ∈ theory M x :=
      columns_of_members ord (ipra_fact [ord] => order_ideal ord) (B := K₀) fun {Z} z =>
        ⟨z.integral, ipra_fact [ord, hK₀, he_in, iz := z.integral] =>
          latticeMem_congr hK₀.andE₁ hK₀.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
            (int_algMul ord iz ord.andE₂.andE₂.andE₁) iz
            (algMul_right_unit ord)
            (ideal_left ord hK₀ iz ord.andE₂.andE₂.andE₁ he_in)⟩
    have hdvd1 : dvd (weight K₀ d) one ∈ theory M x :=
      ipra_fact [ord, hK₀, hid_in] =>
        dvd_of_multiple ((subideal_index (order_ideal ord) hK₀ hid_in).andE₂.eqTrans (weight_id d)).eqSymm
    have hle1 : le m one ∈ theory M x :=
      ipra_fact [hdvd1, hwK₀] =>
        dvd_le_of_pos (dvd_congr_left hwK₀ hdvd1) (Common.pos_of_one_le (le_refl one))
    exact ipra_fact [hpm, hle1] => lt_irrefl one Fm.bot (lt_of_lt_of_le hpm.andE₁ hle1)
  obtain ⟨V, iV, hpk⟩ := prime_kernel_multiple ord hm iU₀ hnz_U₀
  have hle_UV : KernelLE M x E d m U₀ (algMul E d U₀ V) := by
    intro Z iz mz
    ipra_derive [ord, hm, iU₀, iV, iz, mz]
    have a := order_ideal ord
    have ki := kernel_image ord a iU₀ hm iz mz
    let Q := kernelValue E (identityMat d) d U₀ m Z
    have iQ := ki.andE₂.andE₁
    have eq := ki.andE₂.andE₂.andE₂
    have comm := RationalCoupled.algMul_comm ord.andE₁.andE₁ U₀ V
    have assoc := RationalSelectedTests.algMul_assoc ord.andE₁.andE₁.andE₁ V U₀ Z
    have prod_eq : _ ⊢[PRAAx] matEq (algMul E d (algMul E d U₀ V) Z)
        (scaleMat (natCode m) (algMul E d V Q) d one) d one :=
      ipra_chain matEq_trans [
        matMul_congr_left Z d d one (regRep_congr_matEq (E := E) comm),
        assoc,
        matMul_congr_right (regRep E d V) d d one eq,
        algMul_scale_right (natCode m) E d V Q]
    exact kernel_member ord a (int_algMul ord iU₀ iV) hm iz (order_member ord iz)
      (int_algMul ord iV iQ) (order_member ord (int_algMul ord iV iQ)) prod_eq
  have hm_le_vb : le m vb ∈ theory M x := ipra_fact [hm_le_H, hrange] => le_trans hm_le_H hrange
  obtain ⟨j, hj3, hj_mod, hle_j⟩ :=
    ordered_cover (b := b) ord H m (algMul E d U₀ V) hpm hm_le_vb hpk
  have hlist_b := ordered_list (b := b) ord H
  have hkj : PrimeKernel M x E d m (br.left j) :=
    (hlist_b.kernel j hj3).change_modulus hj_mod
  have hvalid_b := ordered_valid (b := b) ord (ipra_fact [ord] => order_ideal ord) cap_b hmb_b H
  let Kj := idealKernel E (identityMat d) d (br.left j) m
  have hKj : fullIdeal E Kj d ∈ theory M x :=
    ipra_fact [ord, it := hkj.integral, hm] => kernel_full ord (order_ideal ord) it hm
  have hK₀Kj : columnsIn Kj K₀ d d ∈ theory M x :=
    columns_of_members ord hK₀ (B := Kj) fun {Z} z =>
      ⟨z.integral, hle_j Z z.integral (hle_UV Z z.integral z.member)⟩
  have hKjJ : columnsIn Kj J d d ∈ theory M x :=
    columns_of_members ord hJ (B := Kj) fun {Z} z =>
      ⟨z.integral, ipra_fact [ord, hK₀, hKj, hJ, hK₀Kj, hK₀J, iz := z.integral, mz := z.member] =>
        (subideal_member ord hK₀ hKj hK₀Kj iz
          (subideal_member ord hJ hK₀ hK₀J iz mz).andE₁).andE₁⟩
  have hdvd_j : dvd (weight Kj d) m ∈ theory M x :=
    ipra_fact [hJ, hKj, hKjJ, hw] =>
      dvd_congr_right_local hw (dvd_of_multiple (subideal_index hJ hKj hKjJ).andE₂.eqSymm)
  have hdeg_j : (br.degree j ≐ weight Kj d) ∈ theory M x := by
    have h1 : (kernelDegree E (identityMat d) d (br.left j) (br.modulus j) ≐
        kernelDegree E (identityMat d) d (br.left j) m) ∈ theory M x := by
      ipra_derive [hj_mod]
      ipra_rw [hj_mod] using [subst_kernelDegree]
    have h2 := ipra_fact [ord, it := hkj.integral, hm] => order_kernel_weight ord it hm
    exact ipra_fact [h1, h2] => h1.eqTrans h2.eqSymm
  have hlarge_j : le two (weight Kj d) ∈ theory M x :=
    ipra_fact [hl := hlist_b.degree_large hvalid_b hj3, hdeg_j] =>
      le_congr (.eqRefl two) hdeg_j hl
  have hwKj : (weight Kj d ≐ m) ∈ theory M x :=
    ipra_fact [hpm, hdvd_j, hlarge_j] => prime_eq_of_dvd hpm hlarge_j hdvd_j
  have hdeg_eq_mod : (br.degree j ≐ br.modulus j) ∈ theory M x :=
    ipra_fact [hdeg_j, hwKj, hj_mod] => hdeg_j.eqTrans (hwKj.eqTrans hj_mod.eqSymm)
  have hdeg_le_H : le (br.degree j) H ∈ theory M x :=
    ipra_fact [hdeg_j, hwKj, hm_le_H] => le_congr (hdeg_j.eqTrans hwKj).eqSymm (.eqRefl H) hm_le_H
  have hdeg_le_vb : le (br.degree j) vb ∈ theory M x :=
    ipra_fact [hdeg_le_H, hrange] => le_trans hdeg_le_H hrange
  have hj1 : lt j (b.orderedCount H one) ∈ theory M x :=
    (ordered_first_iff (b := b) ord hj3).mpr ⟨hdeg_le_vb, hdeg_eq_mod, hdeg_le_H⟩
  have hsame : sameLattice Kj J d (RationalCosetCode.factorMatrix Kj J d d)
      (RationalIntegralAdjugate.adj (RationalCosetCode.factorMatrix Kj J d d) d) ∈ theory M x :=
    ipra_fact [hKj, hJ, hKjJ, hwKj, hw] =>
      sameLattice_of_index hKj.andE₁ hKj.andE₂.andE₁ hJ.andE₁ hKjJ (hwKj.eqTrans hw.eqSymm)
  have hJKj : columnsIn J Kj d d ∈ theory M x :=
    columns_of_members ord hKj (B := J) fun {Z} z =>
      ⟨z.integral, ipra_fact [ord, hKj, hJ, hsame, iz := z.integral, mz := z.member] =>
        (subideal_member ord hKj hJ
          (columns_of_factor hJ.andE₁ hJ.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
            hKj.andE₁ hsame.andE₂.andE₁ hsame.andE₂.andE₂.andE₂) iz mz).andE₁⟩
  have hidx : (classIndex E e d D J ≐ classIndex E e d D Kj) ∈ theory M x :=
    classIndex_eq_of_mutual_columns ord hJ hKj hJKj hKjJ
  exact ⟨j, hj1, hj_mod, hJKj, hKjJ, hidx⟩

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
