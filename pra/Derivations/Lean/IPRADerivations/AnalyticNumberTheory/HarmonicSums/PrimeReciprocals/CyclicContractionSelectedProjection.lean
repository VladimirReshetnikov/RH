import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicContractionIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormQuotientPoint
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelQuotient
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderCyclicIndex
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeKernelFiberMultiplicity
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.QuadraticSelfSelectedProjectionBounds

/-! # `SelectedProjection` and class-quotient cardinality bounds via cyclic contraction

Third part of the cyclic-contraction `SelectedProjection` construction:
- `contractionMatchBody`, `contractionMatchMap`, `zeroLabelFilter`
- `classTable_contraction_projects` (atomic parameters, zero `.enlarged` unfolding)
- `CyclicInclusion.selectedProjection_of_contracted_zero`
- `CyclicInclusion.tagImage_card_le_of_contracted_zero`
- `CyclicInclusion.orbitQuotient_selectedProjection`
- `CyclicInclusion.maximalCyclicQuotient_card_le`
- `CyclicInclusion.maximalCyclicQuotient_card_eq`
- `CyclicInclusion.residueOrbit_selectedProjection`
- `CyclicInclusion.residueOrbit_card_le`

Uses opaque atomic-`OrderProgram` helpers for `residueOrbit_*` and `enlarged_maximal.data`
so Lean never unifies `p.d` against `p.enlarged.d`. Placed outside `GRH/` with zero `GRH/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalCosetCode
  (columnsIn columnsBit columnsBit_cases columnsBit_iff subst_columnsBit weight_id
   latticeMem subst_latticeMem)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect integer_mul)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalLatticePreimage (basis subst_basis preimage_mem_iff)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat subst_identityMat matEq matEq_trans matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat subst_scaleMat)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode subst_natCode)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BooleanBits (band_iff)
open LeanProofs.IPRA.Foundations.BoundedClasses (subst_index)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.NaturalHistogram (count count_le_of_inclusion)

private theorem congrInst1_cp {n : ℕ} {Γ : List (Fm PTm n)} (body : PTm 1)
    {x x' : PTm n} (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] inst1 body x ≐ inst1 body x' :=
  Prf.eqCongr body fun j => by fin_cases j; exact hx

private theorem subst_one_cp {n m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- Primitive-recursive test checking that row `j` of `b_ord` has the same modulus as
row `i` of `a_ord` and that `basis K_i V_inc ds dp` equals `K_j` by mutual `columnsIn`. -/
def contractionMatchBody (V_inc : PTm 1) (a_ord b_ord : ClassTable) : PTm 2 :=
  let j := var 0
  let i := fstT (var 1)
  let z := sndT (var 1)
  let mi := inst2 a_ord.m i z
  let mj := inst2 b_ord.m j z
  let Es := inst1 a_ord.E z
  let ds := inst1 a_ord.d z
  let Ep := inst1 b_ord.E z
  let dp := inst1 b_ord.d z
  let Ki := idealKernel Es (identityMat ds) ds (inst2 a_ord.T i z) mi
  let Ji := basis Ki (inst1 V_inc z) ds dp
  let Kj := idealKernel Ep (identityMat dp) dp (inst2 b_ord.T j z) mj
  monus one (eqb mi mj * columnsBit Ji Kj dp dp * columnsBit Kj Ji dp dp)

/-- Primitive-recursive contraction row-matcher returning the first `j < N` matching row `i`. -/
def contractionMatchMap (V_inc : PTm 1) (a_ord b_ord : ClassTable) (N : PTm 1) : PTm 2 :=
  Search.mu (contractionMatchBody V_inc a_ord b_ord) (inst1 N (var 1)) (pairT (var 0) (var 1))

private theorem inst2_contractionMatchBody (V_inc : PTm 1) (a_ord b_ord : ClassTable)
    (j i : PTm 1) {Γ : List (Fm PTm 1)} :
    let Ki := idealKernel a_ord.E (identityMat a_ord.d) a_ord.d (a_ord.left i) (a_ord.modulus i)
    let Ji := basis Ki V_inc a_ord.d b_ord.d
    let Kj := idealKernel b_ord.E (identityMat b_ord.d) b_ord.d (b_ord.left j) (b_ord.modulus j)
    Γ ⊢[PRAAx] inst2 (contractionMatchBody V_inc a_ord b_ord) j (pairT i (var 0)) ≐
      monus one (eqb (a_ord.modulus i) (b_ord.modulus j) *
        columnsBit Ji Kj b_ord.d b_ord.d * columnsBit Kj Ji b_ord.d b_ord.d) := by
  intro Ki Ji Kj
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT i (var 0)] (contractionMatchBody V_inc a_ord b_ord) ≐ _
  simp only [contractionMatchBody, PTm.subst_monus, PTm.subst_mul, subst_eqb, subst_columnsBit,
    subst_basis, subst_idealKernel, subst_identityMat, subst_fstT, subst_sndT, subst_inst1, subst_inst2,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, subst_one_cp]
  have hf := fst_pair (Γ := Γ) i (var 0)
  have hs := snd_pair (Γ := Γ) i (var 0)
  have hmi := congrInst2 a_ord.m hf hs
  have hmj := congrInst2 b_ord.m (.eqRefl j) hs
  have hEs := congrInst1_cp a_ord.E hs
  have hds := congrInst1_cp a_ord.d hs
  have hEp := congrInst1_cp b_ord.E hs
  have hdp := congrInst1_cp b_ord.d hs
  have hV := congrInst1_cp V_inc hs
  have hTi := congrInst2 a_ord.T hf hs
  have hTj := congrInst2 b_ord.T (.eqRefl j) hs
  simp only [inst1_var] at hEs hds hEp hdp hV
  let tmpl : PTm 9 :=
    monus one (eqb (var 0) (var 1) *
      columnsBit (basis (idealKernel (var 2) (identityMat (var 3)) (var 3) (var 7) (var 0)) (var 6) (var 3) (var 5))
                 (idealKernel (var 4) (identityMat (var 5)) (var 5) (var 8) (var 1)) (var 5) (var 5) *
      columnsBit (idealKernel (var 4) (identityMat (var 5)) (var 5) (var 8) (var 1))
                 (basis (idealKernel (var 2) (identityMat (var 3)) (var 3) (var 7) (var 0)) (var 6) (var 3) (var 5))
                 (var 5) (var 5))
  have hcongr := Prf.eqCongr tmpl
    (σ := ![inst2 a_ord.m (fstT (pairT i (var 0))) (sndT (pairT i (var 0))),
            inst2 b_ord.m j (sndT (pairT i (var 0))),
            inst1 a_ord.E (sndT (pairT i (var 0))),
            inst1 a_ord.d (sndT (pairT i (var 0))),
            inst1 b_ord.E (sndT (pairT i (var 0))),
            inst1 b_ord.d (sndT (pairT i (var 0))),
            inst1 V_inc (sndT (pairT i (var 0))),
            inst2 a_ord.T (fstT (pairT i (var 0))) (sndT (pairT i (var 0))),
            inst2 b_ord.T j (sndT (pairT i (var 0)))])
    (σ' := ![a_ord.modulus i, b_ord.modulus j, a_ord.E, a_ord.d, b_ord.E, b_ord.d, V_inc, a_ord.left i, b_ord.left j])
    (fun k => by
      fin_cases k
      · exact hmi
      · exact hmj
      · exact hEs
      · exact hds
      · exact hEp
      · exact hdp
      · exact hV
      · exact hTi
      · exact hTj)
  simp only [tmpl, PTm.subst_monus, PTm.subst_mul, subst_eqb, subst_columnsBit, subst_basis,
    subst_idealKernel, subst_identityMat, Syn.subst_var, subst_one_cp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hcongr
  exact hcongr

private theorem contractionMatchBody_zero_iff
    {M : PRAModel} {x : M.V} (V_inc : PTm 1) (a_ord b_ord : ClassTable) (i j : PTm 1) :
    let Ki := idealKernel a_ord.E (identityMat a_ord.d) a_ord.d (a_ord.left i) (a_ord.modulus i)
    let Ji := basis Ki V_inc a_ord.d b_ord.d
    let Kj := idealKernel b_ord.E (identityMat b_ord.d) b_ord.d (b_ord.left j) (b_ord.modulus j)
    (inst2 (contractionMatchBody V_inc a_ord b_ord) j (pairT i (var 0)) ≐ zero) ∈ theory M x ↔
      (a_ord.modulus i ≐ b_ord.modulus j) ∈ theory M x ∧
      columnsIn Ji Kj b_ord.d b_ord.d ∈ theory M x ∧
      columnsIn Kj Ji b_ord.d b_ord.d ∈ theory M x := by
  intro Ki Ji Kj
  have heq : _ ∈ theory M x := of_derivation .nil (inst2_contractionMatchBody V_inc a_ord b_ord j i)
  have hbit12 : (eqb (a_ord.modulus i) (b_ord.modulus j) * columnsBit Ji Kj b_ord.d b_ord.d ≐ one)
      ∈ theory M x ↔
      (a_ord.modulus i ≐ b_ord.modulus j) ∈ theory M x ∧
      columnsIn Ji Kj b_ord.d b_ord.d ∈ theory M x := by
    have hiff := GeneratedModels.mem_iff_iff.mp (of_derivation (M := M) (x := x) .nil
      (band_iff (Common.eqb_zero_or_one (a_ord.modulus i) (b_ord.modulus j))
        (columnsBit_cases Ji Kj b_ord.d b_ord.d)))
    rw [hiff, mem_and_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ipra_fact [h1] => Common.eq_of_eqb h1,
             (GeneratedModels.mem_iff_iff.mp (of_derivation .nil (columnsBit_iff Ji Kj b_ord.d b_ord.d))).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨ipra_fact [h1] => eqb_of_eq h1,
             (GeneratedModels.mem_iff_iff.mp (of_derivation .nil (columnsBit_iff Ji Kj b_ord.d b_ord.d))).mpr h2⟩
  have hbit123 : (eqb (a_ord.modulus i) (b_ord.modulus j) *
      columnsBit Ji Kj b_ord.d b_ord.d * columnsBit Kj Ji b_ord.d b_ord.d ≐ one) ∈ theory M x ↔
      (a_ord.modulus i ≐ b_ord.modulus j) ∈ theory M x ∧
      columnsIn Ji Kj b_ord.d b_ord.d ∈ theory M x ∧
      columnsIn Kj Ji b_ord.d b_ord.d ∈ theory M x := by
    have hb12 : ([] : List (Fm PTm 1)) ⊢[PRAAx] _ := LeanProofs.IPRA.Foundations.BooleanBits.band_bit
      (Common.eqb_zero_or_one (a_ord.modulus i) (b_ord.modulus j))
      (columnsBit_cases Ji Kj b_ord.d b_ord.d)
    have hiff := GeneratedModels.mem_iff_iff.mp (of_derivation (M := M) (x := x) .nil
      (band_iff hb12 (columnsBit_cases Kj Ji b_ord.d b_ord.d)))
    rw [hiff, mem_and_iff, hbit12]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2,
        (GeneratedModels.mem_iff_iff.mp (of_derivation .nil (columnsBit_iff Kj Ji b_ord.d b_ord.d))).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩,
        (GeneratedModels.mem_iff_iff.mp (of_derivation .nil (columnsBit_iff Kj Ji b_ord.d b_ord.d))).mpr h3⟩
  have hmon : (monus one (eqb (a_ord.modulus i) (b_ord.modulus j) *
      columnsBit Ji Kj b_ord.d b_ord.d * columnsBit Kj Ji b_ord.d b_ord.d) ≐ zero) ∈ theory M x ↔
      (eqb (a_ord.modulus i) (b_ord.modulus j) *
        columnsBit Ji Kj b_ord.d b_ord.d * columnsBit Kj Ji b_ord.d b_ord.d ≐ one) ∈ theory M x := by
    have hb : ([] : List (Fm PTm 1)) ⊢[PRAAx] _ := LeanProofs.IPRA.Foundations.BooleanBits.band_bit
      (LeanProofs.IPRA.Foundations.BooleanBits.band_bit
        (Common.eqb_zero_or_one (a_ord.modulus i) (b_ord.modulus j))
        (columnsBit_cases Ji Kj b_ord.d b_ord.d))
      (columnsBit_cases Kj Ji b_ord.d b_ord.d)
    have hb_mem := of_derivation (M := M) (x := x) .nil hb
    constructor
    · intro hz
      ipra_derive [hb_mem, hz]
      exact .orE hb_mem
        (by
          have h1 : _ ⊢[PRAAx] monus one zero ≐ zero :=
            (congrMonus (.eqRefl one) Prf.hyp0).eqSymm.eqTrans hz.wk
          exact .botE _ (succ_ne_zero ((monus_zero one).eqSymm.eqTrans h1)))
        Prf.hyp0
    · intro h1
      exact ipra_fact [h1] => (congrMonus (.eqRefl one) h1).eqTrans (monus_self one)
  constructor
  · intro hz
    exact hbit123.mp (hmon.mp (ipra_fact [heq, hz] => heq.eqSymm.eqTrans hz))
  · intro h
    have hz := hmon.mpr (hbit123.mpr h)
    exact ipra_fact [heq, hz] => heq.eqTrans hz

private theorem inst2_contractionMatchMap (V_inc : PTm 1) (a_ord b_ord : ClassTable)
    (N i : PTm 1) :
    inst2 (contractionMatchMap V_inc a_ord b_ord N) i (var 0) =
      Search.mu (contractionMatchBody V_inc a_ord b_ord) N (pairT i (var 0)) := by
  simp only [contractionMatchMap, inst2, Search.mu, subst_ap2, subst_inst1, subst_pairT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]

private theorem selected_modulusFilter_iff_local {M : PRAModel} {x : M.V}
    (B : PTm 1) (rows : ClassTable) (t : PTm 1) :
    WeightedSelection.selected M x (modulusFilter B rows) t (var 0) ↔
      le (two + B) (rows.modulus t) ∈ theory M x := by
  unfold WeightedSelection.selected modulusFilter ClassTable.modulus
  simp only [inst2, PTm.subst_monus, subst_inst1, Syn.subst_var,
    Matrix.cons_val_one, Matrix.cons_val_zero, inst1_var]
  rfl

/-- Target zero-label selection filter on `img` along `bp.step t img.principal`. -/
def zeroLabelFilter (img : ClassImage) (bp : ClassTable) : PTm 2 :=
  let z := var 1
  let up (X : PTm 1) : PTm 2 := inst1 X z
  let st := kernelAddress (up bp.E) (up bp.e) (up bp.d) (up bp.D)
    bp.S bp.m (up img.principal)
  let sd := classSeed (up img.E) (up img.e) (up img.d) (up img.D) (up img.width) st
  BoundedClasses.index img.key (up img.rows) z sd

private theorem selected_zeroLabelFilter_iff
    {M : PRAModel} {x : M.V} (img : ClassImage) (bp : ClassTable) (t : PTm 1) :
    WeightedSelection.selected M x (zeroLabelFilter img bp) t (var 0) ↔
      (img.label (bp.step t img.principal) ≐ zero) ∈ theory M x := by
  unfold WeightedSelection.selected ClassImage.label ClassImage.seed ClassTable.step
    ClassTable.right ClassTable.modulus
  change (Syn.subst ![t, var 0] (zeroLabelFilter img bp) ≐ zero) ∈ theory M x ↔ _
  simp only [zeroLabelFilter, subst_index, subst_classSeed, subst_kernelAddress, subst_inst1,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]
  rfl

/-- Atomic-parameter `WeightedSelection.Projects` construction via cyclic contraction
from `a := lowerTable Es es ds Ds H` to `b := ⟨Ep, ep, dp, Dp, identityMat dp, Cb, vb, 0, 0, 0⟩`. -/
theorem classTable_contraction_projects
    {M : PRAModel} {x : M.V}
    {Es es ds Ds Ep ep dp Dp Cb vb H B n k_p V_inc : PTm 1} {F G : PTm 2}
    (ord_s : orderData Es es ds Ds ∈ theory M x)
    (ord_p : orderData Ep ep dp Dp ∈ theory M x)
    (hmb_a : (lowerTable Es es ds Ds H).MaximalBelow M x)
    (hmb_b : (⟨Ep, ep, dp, Dp, identityMat dp, Cb, vb, zero, zero, zero⟩ : ClassTable).MaximalBelow M x)
    (cap_b : le (tableFactor ep dp Dp) Cb ∈ theory M x)
    (hrange : le H vb ∈ theory M x)
    (hV_int : integerRect V_inc ds dp ∈ theory M x)
    (pres_p : ClassPresentations M x Ep ep dp Dp k_p)
    (cong : ((⟨Ep, ep, dp, Dp, identityMat dp, Cb, vb, zero, zero, zero⟩ : ClassTable).tagImage F G).ProductCongruence M x k_p)
    (hcontract_full : ∀ {K : PTm 1}, fullIdeal Es K ds ∈ theory M x →
      fullIdeal Ep (basis K V_inc ds dp) dp ∈ theory M x)
    (hcontract_wt : ∀ {K : PTm 1}, fullIdeal Es K ds ∈ theory M x →
      prime (weight K ds) ∈ theory M x →
      (weight (basis K V_inc ds dp) dp ≐ weight K ds) ∈ theory M x)
    (hpreimage_mem : ∀ {K X : PTm 1}, fullIdeal Es K ds ∈ theory M x →
      integerRect X dp one ∈ theory M x →
      latticeMem (basis K V_inc ds dp) dp X ∈ theory M x →
      latticeMem K ds (matMul V_inc X ds dp one) ∈ theory M x)
    (hexact_wt : ∀ {J : PTm 1}, fullIdeal Ep J dp ∈ theory M x →
      let w := weight J dp
      latticeMem J dp (scaleMat (natCode w) ep dp one) ∈ theory M x ∧
        ∃ X Y, IdealPresentation M x Ep ep dp J w w X Y)
    (hlift_wt : ∀ {𝔭 m X Y : PTm 1}, fullIdeal Ep 𝔭 dp ∈ theory M x →
      (weight 𝔭 dp ≐ m) ∈ theory M x →
      latticeMem 𝔭 dp (scaleMat (natCode m) ep dp one) ∈ theory M x →
      IdealPresentation M x Ep ep dp 𝔭 m m X Y →
      (weight (idealKernel Es (identityMat ds) ds (matMul V_inc Y ds dp one) m) ds ≐ pw m n)
        ∈ theory M x)
    (htrans_res : ∀ {m X Y G_p W_p : PTm 1},
      productResidue Ep ep dp m m X Y G_p W_p ∈ theory M x →
      let ap := fun Z => matMul V_inc Z ds dp one
      productResidue Es es ds m m (ap X) (ap Y) (ap G_p) (ap W_p) ∈ theory M x)
    (hzero : ∀ {T W' R' m H' A' U' L' : PTm 1},
      PrimeKernel M x Es ds m T →
      kernelPair Es es ds T W' R' m H' A' U' L' ∈ theory M x →
      prime m ∈ theory M x →
      (kernelDegree Es (identityMat ds) ds T m ≐ m) ∈ theory M x →
      le (two + B) m ∈ theory M x →
      let K := idealKernel Es (identityMat ds) ds T m
      let J := basis K V_inc ds dp
      (((⟨Ep, ep, dp, Dp, identityMat dp, Cb, vb, zero, zero, zero⟩ : ClassTable).tagImage F G).label
        (classIndex Ep ep dp Dp J) ≐ zero) ∈ theory M x) :
    let a : ClassTable := lowerTable Es es ds Ds H
    let b : ClassTable := ⟨Ep, ep, dp, Dp, identityMat dp, Cb, vb, zero, zero, zero⟩
    let a_ord := a.orderedRows a.v
    let b_ord := b.orderedRows H
    WeightedSelection.Projects M x
      a_ord.degreeTail (modulusFilter B a_ord)
      b_ord.degreeTail (zeroLabelFilter (b.tagImage F G) b_ord.withPartners)
      (contractionMatchMap V_inc a_ord b_ord (b.orderedCount H one))
      (a.orderedCount a.v one) (b.orderedCount H one) n := by
  intro a b a_ord b_ord
  let I_a := a.orderedCount a.v one
  let N := b.orderedCount H one
  let g := contractionMatchMap V_inc a_ord b_ord N
  have cap_a : le (tableFactor es ds Ds) a.C ∈ theory M x := of_derivation .nil (le_refl _)
  have hlist_a := ordered_list (b := a) ord_s a.v
  have hlist_b := ordered_list (b := b) ord_p H
  have hvalid_a := ordered_valid (b := a) ord_s (ipra_fact [o := ord_s] => order_ideal o)
    cap_a hmb_a a.v
  have hvalid_b := ordered_valid (b := b) ord_p (ipra_fact [o := ord_p] => order_ideal o)
    cap_b hmb_b H
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    change le (inst2 (contractionMatchMap V_inc a_ord b_ord N) i (var 0)) N ∈ theory M x
    rw [inst2_contractionMatchMap]
    exact of_derivation .nil (Search.search_spec N zero (pairT i (var 0))).andE₁
  · intro i hi hsel
    have hmod_i : le (two + B) (a_ord.modulus i) ∈ theory M x :=
      (selected_modulusFilter_iff_local B a_ord i).mp hsel
    have hi2 : lt i (a.orderedCount a.v two) ∈ theory M x :=
      ipra_fact [hi, c1 := ordered_cut a a.v] => lt_of_lt_of_le hi c1
    have hi3 : lt i (a.orderedCount a.v (succ two)) ∈ theory M x := ordered_inside hi2
    have hfirst_i := (ordered_first_iff (b := a) ord_s hi3).mp hi
    let m := a_ord.modulus i
    let Ti := a_ord.left i
    have hpm : prime m ∈ theory M x := hlist_a.modulus i hi3
    have hm_pos : le one m ∈ theory M x := ipra_fact [hpm] => le_of_lt hpm.andE₁
    have hki : PrimeKernel M x Es ds m Ti := hlist_a.kernel i hi3
    obtain ⟨_, _, _, _, _, hpair_i⟩ := hvalid_a.pair i hi3
    have hdeg_i : (a_ord.degree i ≐ m) ∈ theory M x := hfirst_i.2.1
    have hm_le_H : le m H ∈ theory M x :=
      ipra_fact [h1 := hfirst_i.1, hdeg_i] => le_congr hdeg_i (.eqRefl H) h1
    let Ki := idealKernel Es (identityMat ds) ds Ti m
    have hKi_full : fullIdeal Es Ki ds ∈ theory M x :=
      ipra_fact [ord_s, it := hki.integral, hm_pos] =>
        kernel_full ord_s (order_ideal ord_s) it hm_pos
    have hwKi : (weight Ki ds ≐ m) ∈ theory M x :=
      ipra_fact [ord_s, it := hki.integral, hm_pos, hdeg_i] =>
        (order_kernel_weight ord_s it hm_pos).eqTrans hdeg_i
    let Ji := basis Ki V_inc ds dp
    have hJi_full : fullIdeal Ep Ji dp ∈ theory M x := hcontract_full hKi_full
    have hpr_Ki : prime (weight Ki ds) ∈ theory M x :=
      ipra_fact [hwKi, hpm] => LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr hwKi.eqSymm hpm
    have hwJi : (weight Ji dp ≐ m) ∈ theory M x :=
      ipra_fact [h1 := hcontract_wt hKi_full hpr_Ki, hwKi] => h1.eqTrans hwKi
    obtain ⟨hmem_Ji, X_J, U_J, hpres_Ji⟩ := hexact_wt hJi_full
    have hmem_m : latticeMem Ji dp (scaleMat (natCode m) ep dp one) ∈ theory M x := by
      ipra_derive [hwJi, hmem_Ji]
      ipra_rw [hwJi] at hmem_Ji using [subst_latticeMem, subst_scaleMat, subst_natCode]
      exact hmem_Ji
    have hpres_m : IdealPresentation M x Ep ep dp Ji m m X_J U_J :=
      hpres_Ji.change_modulus hwJi
    obtain ⟨j0, hj0, hj0_mod, hJ_K0, hK0_J, _⟩ :=
      primeWeight_ideal_matches_orderedRow ord_p hmb_b cap_b hJi_full hwJi hpm hm_le_H hrange hmem_m hpres_m
    have hJ_K0' : columnsIn Ji (idealKernel Ep (identityMat dp) dp (b_ord.left j0) (b_ord.modulus j0))
        dp dp ∈ theory M x := by
      ipra_derive [hj0_mod, hJ_K0]
      ipra_rw [hj0_mod.eqSymm] at hJ_K0 using [subst_columnsIn, subst_idealKernel]
      exact hJ_K0
    have hK0_J' : columnsIn (idealKernel Ep (identityMat dp) dp (b_ord.left j0) (b_ord.modulus j0)) Ji
        dp dp ∈ theory M x := by
      ipra_derive [hj0_mod, hK0_J]
      ipra_rw [hj0_mod.eqSymm] at hK0_J using [subst_columnsIn, subst_idealKernel]
      exact hK0_J
    have hbody0 : (inst2 (contractionMatchBody V_inc a_ord b_ord) j0 (pairT i (var 0)) ≐ zero) ∈ theory M x :=
      (contractionMatchBody_zero_iff V_inc a_ord b_ord i j0).mpr
        ⟨ipra_fact [hj0_mod] => hj0_mod.eqSymm, hJ_K0', hK0_J'⟩
    have hfound := ipra_fact [hbody0, hj0] => Search.search_found hbody0 hj0
    let j := inst2 g i (var 0)
    have hj_lt : lt j N ∈ theory M x := by
      change lt (inst2 (contractionMatchMap V_inc a_ord b_ord N) i (var 0)) N ∈ theory M x
      rw [inst2_contractionMatchMap]; exact ipra_fact [hfound] => hfound.andE₁
    have hbody_j : (inst2 (contractionMatchBody V_inc a_ord b_ord) j (pairT i (var 0)) ≐ zero) ∈ theory M x := by
      change (inst2 (contractionMatchBody V_inc a_ord b_ord)
        (inst2 (contractionMatchMap V_inc a_ord b_ord N) i (var 0)) (pairT i (var 0)) ≐ zero) ∈ theory M x
      rw [inst2_contractionMatchMap]; exact ipra_fact [hfound] => hfound.andE₂.andE₁
    obtain ⟨hm_ij, hJ_Kj, hKj_J⟩ := (contractionMatchBody_zero_iff V_inc a_ord b_ord i j).mp hbody_j
    have hj2 : lt j (b.orderedCount H two) ∈ theory M x :=
      ipra_fact [hj_lt, c1 := ordered_cut b H] => lt_of_lt_of_le hj_lt c1
    have hj3 : lt j (b.orderedCount H (succ two)) ∈ theory M x := ordered_inside hj2
    have hdeg_j : (b_ord.degree j ≐ b_ord.modulus j) ∈ theory M x :=
      ((ordered_first_iff (b := b) ord_p hj3).mp hj_lt).2.1
    have hkj_full : fullIdeal Ep (idealKernel Ep (identityMat dp) dp (b_ord.left j) (b_ord.modulus j)) dp
        ∈ theory M x :=
      ipra_fact [ord_p, it := (hlist_b.kernel j hj3).integral,
        hpm_j := hlist_b.modulus j hj3] =>
        kernel_full ord_p (order_ideal ord_p) it (le_of_lt hpm_j.andE₁)
    have hidx_j : (classIndex Ep ep dp Dp Ji ≐
        classIndex Ep ep dp Dp (idealKernel Ep (identityMat dp) dp (b_ord.left j) (b_ord.modulus j)))
        ∈ theory M x :=
      classIndex_eq_of_mutual_columns ord_p hJi_full hkj_full hJ_Kj hKj_J
    have hzero_Ji := hzero hki hpair_i hpm hdeg_i hmod_i
    have hzero_Kj : ((b.tagImage F G).label (classIndex Ep ep dp Dp
        (idealKernel Ep (identityMat dp) dp (b_ord.left j) (b_ord.modulus j))) ≐ zero) ∈ theory M x :=
      ipra_fact [hzero_Ji, h := (b.tagImage F G).label_congr hidx_j] => h.eqSymm.eqTrans hzero_Ji
    have hzero_step : ((b.tagImage F G).label (b_ord.withPartners.step j b.principal) ≐ zero) ∈ theory M x := by
      obtain ⟨_, _, _, _, _, hpair_j⟩ := hvalid_b.pair j hj3
      have hshift_eq : ((b.tagImage F G).shifted (b_ord.left j) (b_ord.modulus j) (b.tagImage F G).principal ≐
          classIndex Ep ep dp Dp (idealKernel Ep (identityMat dp) dp (b_ord.left j) (b_ord.modulus j)))
          ∈ theory M x := by
        ipra_derive [ord_p, it := (hlist_b.kernel j hj3).integral,
          hpm_j := hlist_b.modulus j hj3]
        exact (kernel_class ord_p
          (class_entry ord_p (class_list ord_p (order_ideal ord_p)).andE₂.andE₁).andE₂.andE₁
          (order_ideal ord_p) it (le_of_lt hpm_j.andE₁) (classIndex_fixed ord_p (order_ideal ord_p))).andE₁
      have hleft0 : ((b.tagImage F G).label
          ((b.tagImage F G).shifted (b_ord.left j) (b_ord.modulus j) (b.tagImage F G).principal) ≐ zero)
          ∈ theory M x :=
        ipra_fact [hzero_Kj, h := (b.tagImage F G).label_congr hshift_eq] => h.eqTrans hzero_Kj
      exact productCongruence_partner_zero_of_zero ord_p pres_p cong hpair_j hleft0
    have hdt_eq : (inst2 a_ord.degreeTail i (var 0) ≐ inst2 b_ord.degreeTail j (var 0)) ∈ theory M x := by
      rw [degreeTail_at, degreeTail_at]
      exact ipra_fact [hdeg_i, hm_ij, hdeg_j] =>
        congrMonus (hdeg_i.eqTrans (hm_ij.eqTrans hdeg_j.eqSymm)) (.eqRefl two)
    exact ⟨hj_lt, (selected_zeroLabelFilter_iff (b.tagImage F G) b_ord.withPartners j).mpr hzero_step, hdt_eq⟩
  · intro j hj _
    have hj2 : lt j (b.orderedCount H two) ∈ theory M x :=
      ipra_fact [hj, c1 := ordered_cut b H] => lt_of_lt_of_le hj c1
    have hj3 : lt j (b.orderedCount H (succ two)) ∈ theory M x := ordered_inside hj2
    let m := b_ord.modulus j
    have hpm : prime m ∈ theory M x := hlist_b.modulus j hj3
    have hm_pos : le one m ∈ theory M x := ipra_fact [hpm] => le_of_lt hpm.andE₁
    have hdeg_j : (b_ord.degree j ≐ m) ∈ theory M x :=
      ((ordered_first_iff (b := b) ord_p hj3).mp hj).2.1
    obtain ⟨_, _, _, _, _, hpair_j⟩ := hvalid_b.pair j hj3
    let 𝔭 := idealKernel Ep (identityMat dp) dp (b_ord.left j) m
    have h𝔭_full : fullIdeal Ep 𝔭 dp ∈ theory M x :=
      ipra_fact [ord_p, it := (hlist_b.kernel j hj3).integral, hm_pos] =>
        kernel_full ord_p (order_ideal ord_p) it hm_pos
    have hw𝔭 : (weight 𝔭 dp ≐ m) ∈ theory M x :=
      ipra_fact [ord_p, it := (hlist_b.kernel j hj3).integral, hm_pos, hdeg_j] =>
        (order_kernel_weight ord_p it hm_pos).eqTrans hdeg_j
    obtain ⟨hmem_w, X_p, Y_p, hpres_w⟩ := paired_presentation ord_p hpair_j
    have hmem_m : latticeMem 𝔭 dp (scaleMat (natCode m) ep dp one) ∈ theory M x := by
      ipra_derive [hw𝔭, hmem_w]
      ipra_rw [hw𝔭] at hmem_w using [subst_latticeMem, subst_scaleMat, subst_natCode]
      exact hmem_w
    have hpres_p : IdealPresentation M x Ep ep dp 𝔭 m m X_p Y_p :=
      hpres_w.change_modulus hw𝔭
    let L_p := idealKernel Es (identityMat ds) ds (matMul V_inc Y_p ds dp one) m
    have hLp_full : fullIdeal Es L_p ds ∈ theory M x :=
      ipra_fact [ord_s, hV_int, iy := hpres_p.integral.2, hm_pos] =>
        kernel_full ord_s (order_ideal ord_s) (integer_mul hV_int iy) hm_pos
    have hLp_wt : (weight L_p ds ≐ pw m n) ∈ theory M x :=
      hlift_wt h𝔭_full hw𝔭 hmem_m hpres_p
    let hit : PTm 2 := eqb g (inst1 j (var 1))
    have hhit_iff : ∀ i, (inst2 hit i (var 0) ≐ one) ∈ theory M x ↔ (inst2 g i (var 0) ≐ j) ∈ theory M x := by
      intro i
      unfold hit
      simp only [inst2, subst_eqb, subst_inst1, Syn.subst_var, Matrix.cons_val_zero,
        Matrix.cons_val_one, inst1_var]
      exact ⟨fun h => ipra_fact [h] => Common.eq_of_eqb h, fun h => ipra_fact [h] => eqb_of_eq h⟩
    have hcount_eq : (count g I_a (var 0) j ≐ count hit I_a (var 0) one) ∈ theory M x := by
      have h1 := count_le_of_inclusion (g := g) (h := hit) (N := I_a) (y := var 0) (z := var 0) (u := j) (v := one)
        (fun i _ hg => (hhit_iff i).mpr hg)
      have h2 := count_le_of_inclusion (g := hit) (h := g) (N := I_a) (y := var 0) (z := var 0) (u := one) (v := j)
        (fun i _ hh => (hhit_iff i).mp hh)
      exact ipra_fact [h1, h2] => le_antisymm h1 h2
    have hcut_a : le I_a (a.orderedCount a.v (succ two)) ∈ theory M x :=
      ipra_fact [c1 := ordered_cut a a.v, c2 := ordered_length a a.v] => le_trans c1 c2
    have hhit_spec : ∀ i, (inst2 hit i (var 0) ≐ one) ∈ theory M x →
        (a_ord.modulus i ≐ m) ∈ theory M x ∧
        columnsIn (basis (idealKernel Es (identityMat ds) ds (a_ord.left i) (a_ord.modulus i)) V_inc ds dp) 𝔭
          dp dp ∈ theory M x := by
      intro i hh
      have hgi := (hhit_iff i).mp hh
      have hlt_g : lt (inst2 (contractionMatchMap V_inc a_ord b_ord N) i (var 0)) N ∈ theory M x :=
        ipra_fact [hgi, hj] => lt_congr hgi.eqSymm (.eqRefl N) hj
      rw [inst2_contractionMatchMap] at hlt_g
      have hbody := ipra_fact [hlt_g] =>
        .impE (Search.search_spec N zero (pairT i (var 0))).andE₂.andE₁ hlt_g
      have hgi' : (Search.mu (contractionMatchBody V_inc a_ord b_ord) N (pairT i (var 0)) ≐ j) ∈ theory M x := by
        change (inst2 (contractionMatchMap V_inc a_ord b_ord N) i (var 0) ≐ j) ∈ theory M x at hgi
        rwa [inst2_contractionMatchMap] at hgi
      have hbody' : (inst2 (contractionMatchBody V_inc a_ord b_ord) j (pairT i (var 0)) ≐ zero) ∈ theory M x :=
        ipra_fact [hbody, hgi'] =>
          (congrInst2 (contractionMatchBody V_inc a_ord b_ord) hgi' (.eqRefl _)).eqSymm.eqTrans hbody
      obtain ⟨hmod_i, hJi_𝔭, _⟩ := (contractionMatchBody_zero_iff V_inc a_ord b_ord i j).mp hbody'
      exact ⟨hmod_i, hJi_𝔭⟩
    have hbound : le (count hit I_a (var 0) one) n ∈ theory M x :=
      fiber_count_le_of_kernel_subideal ord_s hlist_a hvalid_a hcut_a hcut_a hpm
        (fun i _ hh => (hhit_spec i hh).1)
        (fun i hi hh => by
          have hi3 := ipra_fact [hi, hcut_a] => lt_of_lt_of_le hi hcut_a
          have hdeg_i := ((ordered_first_iff (b := a) ord_s hi3).mp hi).2.1
          have hm_i := (hhit_spec i hh).1
          exact ipra_fact [hdeg_i, hm_i] => le_congr (.eqRefl m) (hdeg_i.eqTrans hm_i).eqSymm (le_refl m))
        hLp_full hLp_wt
        (fun i hi hh Z hZ => by
          obtain ⟨hm_i, hJi_𝔭⟩ := hhit_spec i hh
          have hi3 := ipra_fact [hi, hcut_a] => lt_of_lt_of_le hi hcut_a
          have hki : PrimeKernel M x Es ds m (a_ord.left i) := (hlist_a.kernel i hi3).change_modulus hm_i
          have hKi_full : fullIdeal Es (idealKernel Es (identityMat ds) ds (a_ord.left i) m) ds ∈ theory M x :=
            ipra_fact [ord_s, it := hki.integral, hm_pos] =>
              kernel_full ord_s (order_ideal ord_s) it hm_pos
          have hJi_𝔭' : columnsIn (basis
              (idealKernel Es (identityMat ds) ds (a_ord.left i) m) V_inc ds dp) 𝔭 dp dp ∈ theory M x := by
            ipra_derive [hm_i, hJi_𝔭]
            ipra_rw [hm_i] at hJi_𝔭 using [subst_columnsIn, subst_basis, subst_idealKernel]
            exact hJi_𝔭
          have hX_in_Ji : latticeMem (basis
              (idealKernel Es (identityMat ds) ds (a_ord.left i) m) V_inc ds dp) dp X_p ∈ theory M x :=
            ipra_fact [ord_p, hJi := hcontract_full hKi_full, h𝔭_full, hJi_𝔭',
              ix := hpres_p.integral.1, mx := hpres_p.member] =>
              (subideal_member ord_p h𝔭_full hJi hJi_𝔭' ix mx).andE₁
          have hVX_in_Ki : latticeMem (idealKernel Es (identityMat ds) ds (a_ord.left i) m)
              ds (matMul V_inc X_p ds dp one) ∈ theory M x :=
            hpreimage_mem hKi_full hpres_p.integral.1 hX_in_Ji
          have hlink_s : ∃ Q, kernelLink Es ds (matMul V_inc X_p ds dp one) m (a_ord.left i) Q ∈ theory M x := by
            have iVX : integerRect (matMul V_inc X_p ds dp one) ds one ∈ theory M x :=
              ipra_fact [hV_int, ix := hpres_p.integral.1] => integer_mul hV_int ix
            have img := ipra_fact [ord_s, it := hki.integral, hm_pos, iVX, hVX_in_Ki] =>
              kernel_image ord_s (order_ideal ord_s) it hm_pos iVX hVX_in_Ki
            obtain ⟨_, t⟩ := mem_and_iff.mp img
            obtain ⟨iQ, t⟩ := mem_and_iff.mp t
            obtain ⟨_, eq⟩ := mem_and_iff.mp t
            refine ⟨_, ipra_fact [ord_s, it := hki.integral, iQ, eq] =>
              .andI it (.andI iQ (matEq_trans (RationalCoupled.algMul_comm ord_s.andE₁.andE₁ _ _) eq))⟩
          obtain ⟨Q, hlink_Q⟩ := hlink_s
          obtain ⟨G_p, W_p, hr_p⟩ := hpres_p.residue
          have hr_s := htrans_res hr_p
          exact ipra_fact [ord_s, hm_pos, hr_s, hlink_Q,
            iz := hZ.integral, mz := hZ.member] =>
            paired_kernel_member ord_s (order_ideal ord_s)
              (presentation_pair ord_s hm_pos hr_s) hlink_Q iz mz)
    exact ipra_fact [hcount_eq, hbound] => le_congr hcount_eq.eqSymm (.eqRefl n) hbound

/-- General `CyclicInclusion` construction of `p.SelectedProjection s M x F G B n`
from a zero-label proof on every contracted prime kernel `contractedIdeal s p I K`
over a degree-1 prime kernel `K` of `s.enlarged` at prime modulus `m ≥ 2 + B`. -/
theorem _root_.LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.CyclicInclusion.selectedProjection_of_contracted_zero
    {M : PRAModel} {x : M.V} {s p : OrderProgram} {S P I n k_p B : PTm 1} {F G : PTm 2}
    (c : CyclicInclusion M x s p S P I n)
    (orig : matEq (matMul S I s.d s.d p.d) I s.d p.d ∈ theory M x)
    (pres_p : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p)
    (cong : (p.enlarged.tagImage F G).ProductCongruence M x k_p)
    (hzero : ∀ {T W' R' m H' A' U' L' : PTm 1},
      PrimeKernel M x s.enlarged.E s.enlarged.d m T →
      kernelPair s.enlarged.E s.enlarged.e s.enlarged.d T W' R' m H' A' U' L' ∈ theory M x →
      prime m ∈ theory M x →
      (kernelDegree s.enlarged.E (identityMat s.enlarged.d) s.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B) m ∈ theory M x →
      let K := idealKernel s.enlarged.E (identityMat s.enlarged.d) s.enlarged.d T m
      let J := contractedIdeal s p I K
      ((p.enlarged.tagImage F G).label
        (classIndex p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D J) ≐ zero) ∈ theory M x) :
    p.SelectedProjection s M x F G B n := by
  let u := p.enlarged
  let v := s.enlarged
  let L := p.comparisonCut s F G B n
  let H := pw two L
  let a := lowerTable v.E v.e v.d v.D H
  let r := (u.tagImage F G).card
  let b := upperTable u.E u.e u.d u.D r L
  let V_inc := transportMatrix p s I
  have hmax_p := OrderProgram.enlarged_maximal (p := p) c.inclusion.source
  have hmax_s := OrderProgram.enlarged_maximal (p := s) c.inclusion.target
  have cap_b := (euler_capacity (M := M) (x := x) u.E u.e u.d u.D (identityMat u.d) r L
    (classSurfaceCost u.e u.d u.D)).1
  have hrange := euler_range hmax_p.data (identityMat u.d) r L (classSurfaceCost u.e u.d u.D)
  refine ⟨modulusFilter B (a.orderedRows a.v),
          zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners,
          contractionMatchMap V_inc (a.orderedRows a.v) (b.orderedRows H) (b.orderedCount H one),
          fun t _ hmod => (selected_modulusFilter_iff_local B (a.orderedRows a.v) t).mpr hmod,
          fun t _ _ hsel => (selected_zeroLabelFilter_iff (b.tagImage F G) (b.orderedRows H).withPartners t).mp hsel,
          classTable_contraction_projects hmax_s.data hmax_p.data
            (maximal_of_all (b := a) hmax_s.test)
            (maximal_of_all (b := b) hmax_p.test)
            cap_b hrange (c.inclusion.matrix c.law).1 pres_p cong
            (fun hK => c.contracted hK)
            (fun hK hp => c.contract_index hK hp)
            (fun hK ix hmem =>
              ipra_fact [op := hmax_p.data, os := hmax_s.data, iv := (c.inclusion.matrix c.law).1,
                hK, ix, hmem] =>
                (preimage_mem_iff iv hK.andE₁ hK.andE₂.andE₁
                  os.andE₂.andE₂.andE₂.andE₂ op.andE₂.andE₂.andE₂.andE₂ ix).iffMp hmem)
            (fun hJ => OrderProgram.enlarged_ideal_at_weight p c.inclusion.source hJ)
            (fun h𝔭 hw hmem hpres => c.lifted_kernel_weight_pow orig h𝔭 hw hmem hpres)
            (fun hr => transport_productResidue c.inclusion c.law hr)
            hzero⟩

/-- Tag-image cardinality bound `card ≤ n` from a contracted degree-1 zero-label proof. -/
theorem _root_.LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.CyclicInclusion.tagImage_card_le_of_contracted_zero
    {M : PRAModel} {x : M.V} {s p : OrderProgram} {S P I n k_p B : PTm 1} {F G : PTm 2}
    (c : CyclicInclusion M x s p S P I n)
    (orig : matEq (matMul S I s.d s.d p.d) I s.d p.d ∈ theory M x)
    (pres_p : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p)
    (cong : (p.enlarged.tagImage F G).ProductCongruence M x k_p)
    (hzero : ∀ {T W' R' m H' A' U' L' : PTm 1},
      PrimeKernel M x s.enlarged.E s.enlarged.d m T →
      kernelPair s.enlarged.E s.enlarged.e s.enlarged.d T W' R' m H' A' U' L' ∈ theory M x →
      prime m ∈ theory M x →
      (kernelDegree s.enlarged.E (identityMat s.enlarged.d) s.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B) m ∈ theory M x →
      let K := idealKernel s.enlarged.E (identityMat s.enlarged.d) s.enlarged.d T m
      let J := contractedIdeal s p I K
      ((p.enlarged.tagImage F G).label
        (classIndex p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D J) ≐ zero) ∈ theory M x) :
    le (p.enlarged.tagImage F G).card n ∈ theory M x :=
  (c.selectedProjection_of_contracted_zero orig pres_p cong hzero).card_le
    c.inclusion.source c.inclusion.target pres_p cong

/-- Unconditional `SelectedProjection` for `orbitQuotient` of a cyclic inclusion's
relative norm map. -/
theorem _root_.LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.CyclicInclusion.orbitQuotient_selectedProjection
    {M : PRAModel} {x : M.V} {s p : OrderProgram} {S P I n k_s k_p B : PTm 1}
    (c : CyclicInclusion M x s p S P I n)
    (orig : matEq (matMul S I s.d s.d p.d) I s.d p.d ∈ theory M x)
    (pres_s : ClassPresentations M x s.enlarged.E s.enlarged.e s.enlarged.d s.enlarged.D k_s)
    (pres_p : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p) :
    let ν := cyclicReader s p (transportMatrix s s S) P n
    let U := normReader s.enlarged p.enlarged ν n k_s
    p.SelectedProjection s M x (orbitReader s.enlarged p.enlarged U k_p) zero B n := by
  intro ν U
  have hhom : ClassHom M x s.enlarged p.enlarged k_s k_p U :=
    c.cyclic.relativeNorm.classHom pres_s pres_p
  refine c.selectedProjection_of_contracted_zero orig pres_p hhom.quotient_congruence ?_
  intro T W' R' m H' A' U' L' hkern hpair hpm hdeg _
  have hord_s := (OrderProgram.enlarged_maximal (p := s) c.inclusion.target).data
  have hord_p := (OrderProgram.enlarged_maximal (p := p) c.inclusion.source).data
  have hm_pos : le one m ∈ theory M x := ipra_fact [hpm] => le_of_lt hpm.andE₁
  let K := idealKernel s.enlarged.E (identityMat s.enlarged.d) s.enlarged.d T m
  let J := contractedIdeal s p I K
  have hK_full : fullIdeal s.enlarged.E K s.enlarged.d ∈ theory M x :=
    ipra_fact [hord_s, it := hkern.integral, hm_pos] => kernel_full hord_s (order_ideal hord_s) it hm_pos
  have hJ_full : fullIdeal p.enlarged.E J p.enlarged.d ∈ theory M x := c.contracted hK_full
  have hJ_act : p.enlarged.Active M x (classIndex p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D J) :=
    ipra_fact [hord_p, hJ_full] => (class_list hord_p hJ_full).andE₂.andE₁
  have htag := c.prime_kernel_tag pres_s hpair (ipra_fact [hdeg, hpm] =>
    LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr hdeg.eqSymm hpm)
  have hi_act : s.enlarged.Active M x (kernelAddress s.enlarged.E s.enlarged.e s.enlarged.d s.enlarged.D T m
      (classIndex s.enlarged.E s.enlarged.e s.enlarged.d s.enlarged.D (identityMat s.enlarged.d))) :=
    ipra_fact [hord_s, it := hkern.integral, hm_pos] =>
      (kernel_address hord_s it hm_pos (class_list hord_s (order_ideal hord_s)).andE₂.andE₁).andE₂.andE₁
  exact (hhom.quotient_zero_iff hJ_act).mpr ⟨_, hi_act, ipra_fact [htag] => htag.eqSymm⟩

/-- Unconditional upper bound `(maximalCyclicQuotient s p S P n).card ≤ n`. -/
theorem _root_.LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.CyclicInclusion.maximalCyclicQuotient_card_le
    {M : PRAModel} {x : M.V} {s p : OrderProgram} {S P I n : PTm 1}
    (c : CyclicInclusion M x s p S P I n)
    (orig : matEq (matMul S I s.d s.d p.d) I s.d p.d ∈ theory M x) :
    le (maximalCyclicQuotient s p S P n).card n ∈ theory M x := by
  have pres_s := OrderProgram.enlarged_presentations (p := s) c.inclusion.target
  have pres_p := OrderProgram.enlarged_presentations (p := p) c.inclusion.source
  have hproj := c.orbitQuotient_selectedProjection (B := zero) orig pres_s pres_p
  exact hproj.quotient_le c.inclusion.source c.inclusion.target
    (c.cyclic.relativeNorm.classHom pres_s pres_p)

/-- Exact equality `(maximalCyclicQuotient s p S P n).card ≐ n` when matched with a
lower bound (e.g. from `CyclicInclusion.index_of_samples` or `index_of_real_sum`). -/
theorem _root_.LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.CyclicInclusion.maximalCyclicQuotient_card_eq
    {M : PRAModel} {x : M.V} {s p : OrderProgram} {S P I n : PTm 1}
    (c : CyclicInclusion M x s p S P I n)
    (orig : matEq (matMul S I s.d s.d p.d) I s.d p.d ∈ theory M x)
    (hlow : le n (maximalCyclicQuotient s p S P n).card ∈ theory M x) :
    ((maximalCyclicQuotient s p S P n).card ≐ n) ∈ theory M x :=
  ipra_fact [hhi := c.maximalCyclicQuotient_card_le orig, hlow] => le_antisymm hhi hlow

private theorem opaque_residueOrbit_congruence
    {M : PRAModel} {x : M.V} {v u : OrderProgram} {k_s k_p r : PTm 1} {F₀ U : PTm 2}
    (ord_u : orderData u.E u.e u.d u.D ∈ theory M x)
    (pres_u : ClassPresentations M x u.E u.e u.d u.D k_p)
    (t : NormTag M x u.E u.d r F₀)
    (hr : dvd r k_p ∈ theory M x)
    (hhom : ClassHom M x v u k_s k_p U) :
    (u.tagImage (classResidueTag u.E u.e u.d u.D k_p F₀)
      (orbitReader v u U k_p)).ProductCongruence M x k_p :=
  ClassImage.product_congruence ord_u pres_u (t.congruence pres_u ord_u hr) hhom.orbit_congruence

private theorem opaque_residueOrbit_label_zero
    {M : PRAModel} {x : M.V} {v u : OrderProgram} {k_s k_p r T m J : PTm 1} {F₀ U : PTm 2}
    (ord_v : orderData v.E v.e v.d v.D ∈ theory M x)
    (ord_u : orderData u.E u.e u.d u.D ∈ theory M x)
    (pres_u : ClassPresentations M x u.E u.e u.d u.D k_p)
    (t : NormTag M x u.E u.d r F₀)
    (hr : dvd r k_p ∈ theory M x)
    (hhom : ClassHom M x v u k_s k_p U)
    (itT : integerRect T v.d one ∈ theory M x)
    (hm_pos : le one m ∈ theory M x)
    (hJ_full : fullIdeal u.E J u.d ∈ theory M x)
    (hwJ : (weight J u.d ≐ m) ∈ theory M x)
    (hcop : (gcd r m ≐ one) ∈ theory M x)
    (hval : (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (htag : (inst2 U (kernelAddress v.E v.e v.d v.D T m
        (classIndex v.E v.e v.d v.D (identityMat v.d))) (var 0) ≐
      classIndex u.E u.e u.d u.D J) ∈ theory M x) :
    ((u.tagImage (classResidueTag u.E u.e u.d u.D k_p F₀)
      (orbitReader v u U k_p)).label (classIndex u.E u.e u.d u.D J) ≐ zero) ∈ theory M x := by
  let idxJ := classIndex u.E u.e u.d u.D J
  let img := u.tagImage (classResidueTag u.E u.e u.d u.D k_p F₀) (orbitReader v u U k_p)
  have hJ_act : u.Active M x idxJ :=
    ipra_fact [ord_u, hJ_full] => (class_list ord_u hJ_full).andE₂.andE₁
  have hp_act : u.Active M x img.principal := ClassImage.principal_live (b := img) ord_u
  have hF_J : (inst2 img.F idxJ (var 0) ≐ inst2 img.F img.principal (var 0)) ∈ theory M x := by
    have h1 := t.index pres_u ord_u hr hJ_full (by
      ipra_derive [hwJ, hcop]; ipra_rw [hwJ] using [Gcd.congrGcd]; exact hcop)
    have h2 : (inst2 img.F img.principal (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x := by
      have hid_full := ipra_fact [ord_u] => order_ideal ord_u
      have hcop1 : (gcd r (weight (identityMat u.d) u.d) ≐ one) ∈ theory M x := by
        ipra_derive []
        ipra_rw [weight_id u.d] using [Gcd.congrGcd]
        exact coprime_one r
      have h1' := t.index pres_u ord_u hr hid_full hcop1
      ipra_derive [h1']
      ipra_rw [weight_id u.d] at h1' using [subst_inst2]
      exact h1'
    exact ipra_fact [h1, h2, hval, hwJ] =>
      (h1.eqTrans (congrInst2 F₀ hwJ (.eqRefl _))).eqTrans (hval.eqTrans h2.eqSymm)
  have hi_act : v.Active M x (kernelAddress v.E v.e v.d v.D T m
      (classIndex v.E v.e v.d v.D (identityMat v.d))) :=
    ipra_fact [ord_v, itT, hm_pos] =>
      (kernel_address ord_v itT hm_pos (class_list ord_v (order_ideal ord_v)).andE₂.andE₁).andE₂.andE₁
  have hG_J : (inst2 img.G idxJ (var 0) ≐ inst2 img.G img.principal (var 0)) ∈ theory M x :=
    (hhom.orbit_unit_iff hJ_act).mpr ⟨_, hi_act, ipra_fact [htag] => htag.eqSymm⟩
  have heq_lab := (ClassImage.equal_tags (b := img) ord_u hJ_act hp_act).mpr ⟨hF_J, hG_J⟩
  have hprinc : (img.label img.principal ≐ zero) ∈ theory M x :=
    ipra_fact [ord_u] => ClassImage.label_principal (b := img) ord_u
  exact ipra_fact [heq_lab, hprinc] => heq_lab.eqTrans hprinc

/-- `SelectedProjection` pairing a base `NormTag` `F₀` with the `s.enlarged → p.enlarged`
relative-norm coset reader `orbitReader s.enlarged p.enlarged U k_p`. -/
theorem _root_.LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.CyclicInclusion.residueOrbit_selectedProjection
    {M : PRAModel} {x : M.V} {s p : OrderProgram} {S P I n k_s k_p r B : PTm 1} {F₀ : PTm 2}
    (c : CyclicInclusion M x s p S P I n)
    (orig : matEq (matMul S I s.d s.d p.d) I s.d p.d ∈ theory M x)
    (pres_s : ClassPresentations M x s.enlarged.E s.enlarged.e s.enlarged.d s.enlarged.D k_s)
    (pres_p : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p)
    (t : NormTag M x p.enlarged.E p.enlarged.d r F₀)
    (hr : dvd r k_p ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      PrimeKernel M x s.enlarged.E s.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree s.enlarged.E (identityMat s.enlarged.d) s.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x) :
    let ν := cyclicReader s p (transportMatrix s s S) P n
    let U := normReader s.enlarged p.enlarged ν n k_s
    p.SelectedProjection s M x
      (classResidueTag p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p F₀)
      (orbitReader s.enlarged p.enlarged U k_p) B n := by
  intro ν U
  have hord_s := (OrderProgram.enlarged_maximal (p := s) c.inclusion.target).data
  have hord_p := (OrderProgram.enlarged_maximal (p := p) c.inclusion.source).data
  have hhom : ClassHom M x s.enlarged p.enlarged k_s k_p U :=
    c.cyclic.relativeNorm.classHom pres_s pres_p
  have cong : (p.enlarged.tagImage
      (classResidueTag p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p F₀)
      (orbitReader s.enlarged p.enlarged U k_p)).ProductCongruence M x k_p :=
    opaque_residueOrbit_congruence hord_p pres_p t hr hhom
  refine c.selectedProjection_of_contracted_zero orig pres_p cong ?_
  intro T W' R' m H' A' U' L' hkern hpair hpm hdeg hmod
  have hm_pos : le one m ∈ theory M x := ipra_fact [hpm] => le_of_lt hpm.andE₁
  let K := idealKernel s.enlarged.E (identityMat s.enlarged.d) s.enlarged.d T m
  let J := contractedIdeal s p I K
  have hK_full : fullIdeal s.enlarged.E K s.enlarged.d ∈ theory M x :=
    ipra_fact [hord_s, it := hkern.integral, hm_pos] => kernel_full hord_s (order_ideal hord_s) it hm_pos
  have hJ_full : fullIdeal p.enlarged.E J p.enlarged.d ∈ theory M x := c.contracted hK_full
  have hwK : (weight K s.enlarged.d ≐ m) ∈ theory M x :=
    ipra_fact [hord_s, it := hkern.integral, hm_pos, hdeg] => (order_kernel_weight hord_s it hm_pos).eqTrans hdeg
  have hprK : prime (weight K s.enlarged.d) ∈ theory M x :=
    ipra_fact [hwK, hpm] => LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr hwK.eqSymm hpm
  have hwJ : (weight J p.enlarged.d ≐ m) ∈ theory M x :=
    ipra_fact [h1 := c.contract_index hK_full hprK, hwK] => h1.eqTrans hwK
  obtain ⟨hcop, hval⟩ := htag_one hkern hpm hdeg hmod
  have htag := c.prime_kernel_tag pres_s hpair (ipra_fact [hdeg, hpm] =>
    LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr hdeg.eqSymm hpm)
  exact opaque_residueOrbit_label_zero hord_s hord_p pres_p t hr hhom hkern.integral hm_pos
    hJ_full hwJ hcop hval htag

/-- Cardinality upper bound `card ≤ n` for the `NormTag × orbitReader` image on `p.enlarged`. -/
theorem _root_.LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.CyclicInclusion.residueOrbit_card_le
    {M : PRAModel} {x : M.V} {s p : OrderProgram} {S P I n k_s k_p r B : PTm 1} {F₀ : PTm 2}
    (c : CyclicInclusion M x s p S P I n)
    (orig : matEq (matMul S I s.d s.d p.d) I s.d p.d ∈ theory M x)
    (pres_s : ClassPresentations M x s.enlarged.E s.enlarged.e s.enlarged.d s.enlarged.D k_s)
    (pres_p : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p)
    (t : NormTag M x p.enlarged.E p.enlarged.d r F₀)
    (hr : dvd r k_p ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      PrimeKernel M x s.enlarged.E s.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree s.enlarged.E (identityMat s.enlarged.d) s.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x) :
    let ν := cyclicReader s p (transportMatrix s s S) P n
    let U := normReader s.enlarged p.enlarged ν n k_s
    le (p.enlarged.tagImage
      (classResidueTag p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p F₀)
      (orbitReader s.enlarged p.enlarged U k_p)).card n ∈ theory M x := by
  intro ν U
  have hord_p := (OrderProgram.enlarged_maximal (p := p) c.inclusion.source).data
  have hhom : ClassHom M x s.enlarged p.enlarged k_s k_p U :=
    c.cyclic.relativeNorm.classHom pres_s pres_p
  have cong : (p.enlarged.tagImage
      (classResidueTag p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p F₀)
      (orbitReader s.enlarged p.enlarged U k_p)).ProductCongruence M x k_p :=
    opaque_residueOrbit_congruence hord_p pres_p t hr hhom
  exact (c.residueOrbit_selectedProjection orig pres_s pres_p t hr htag_one).card_le
    c.inclusion.source c.inclusion.target pres_p cong

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
