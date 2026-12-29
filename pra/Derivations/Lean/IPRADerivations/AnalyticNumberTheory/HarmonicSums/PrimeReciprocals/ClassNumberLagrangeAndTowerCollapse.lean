import IPRADerivations.Combinatorics.FiniteQuotients.CompletionLagrangeDivisibility
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerClassAnnihilation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicCharacterExactOrder

/-! # Class-number Lagrange divisibility, Euler sum annihilation, and prime-power tower collapse

Connects:
- `Combinatorics.TranslationLabels` (`CompletionLagrangeDivisibility`: `dvd_size_of_completion_model`,
  `sum_rowMove_eq`, `sum_affinePairSummand`)
- `ModularArithmetic.PrimePowerClassAnnihilation` (`dvd_sum_of_bounded`, `dvd_of_dvd_add_right`,
  `primePowerChar_eq_zero_of_dvd_val_add_mul`, `lt_val_of_dvd_mul_primePowerChar_ne_zero`)
- `CyclicCharacterExactOrder` (`CyclicNormCharacter`, `OnClasses`, `addOrder`, `SplitFamily`)

to prove:
1. Exact Lagrange divisibility between `ClassImage`s and into `OrderProgram.classNumber`
   (`ClassImage.ProductCongruence.dvd_card_of_refines`,
    `ClassImage.ProductCongruence.card_dvd_classNumber`,
    `OrderProgram.values_card_dvd_classNumber`), plus modulus invariance of `classResidueTag`
   (`NormTag.classResidueTag_congr_modulus`).
2. Euler permutation-sum annihilation and exact subgroup divisibility without coset or product
   recursion (`OnClasses.{dvd_card_mul_at_index,dvd_card_mul_read,addOrder_dvd_card}`,
   `CyclicNormCharacter.{card_dvd_enlarged_classNumber,card_dvd_enlarged_classNumber_canonical,
    addOrder_dvd_card,addOrder_dvd_enlarged_classNumber,dvd_enlarged_classNumber_mul_read,
    dvd_enlarged_classNumber_mul_of_fullIdeal,dvd_enlarged_classNumber_of_coprime_fullIdeal}`).
3. Class-number `p`-valuation tower collapse for `primePowerCharTag`:
   - `OrderProgram.enlarged_classNumber_one_le`
   - `integralCycle_primePowerChar_eq_zero_above_classNumber_val_of_fullIdeal`
   - `integralCycle_primePowerChar_reader_eq_zero_above_classNumber_val`
   - `integralCycle_primePowerChar_card_eq_one_above_classNumber_val`
   - `integralCycle_lt_val_classNumber_of_fullIdeal_char_ne_zero`
   - Specializations to `Conductor.cyclotomicOrder` and `SplitFamily`.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.RationalCyclicAction (integralCycle)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (addOrder coprime_primePowerModulus_of_coprime_prime dvd_addOrder_of_dvd_mul
   dvd_of_dvd_add_right dvd_primePowerModulus_of_le dvd_sum_of_bounded
   lt_val_of_dvd_mul_primePowerChar_ne_zero primePowerChar primePowerCharTag
   primePowerCharTag_at primePowerChar_eq_zero_of_dvd_val_add_mul
   primePowerModulus primePowerModulus_one_le)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (dvd_of_exponent_le val)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi (SplitFamily)
open LeanProofs.IPRA.Combinatorics.TranslationLabels
  (affinePairSummand affinePairSummand_at compSummand compSummand_at completion
   dvd_size_of_completion_model hasLabel hasLabel_of_eq realizes realizesRow rowMove rowMove_at
   subst_realizesRow sum_affinePairSummand sum_rowMove_eq)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInto)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_and_iff of_derivation theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_pair_iff bounded_test_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Lagrange divisibility for `ClassImage` & `OrderProgram.classNumber`
-- ============================================================================

/-- Projection `i ↦ b.label (c.decode i)` from class image `c` to class image `b`. -/
def classImageProjection (c b : ClassImage) : PTm 2 :=
  inst2 b.encoder (inst2 c.decoder (var 0) (var 1)) (var 1)

theorem classImageProjection_at (c b : ClassImage) (i : PTm 1) :
    inst2 (classImageProjection c b) i (var 0) = b.label (c.decode i) := by
  change Syn.subst ![i, var 0] (classImageProjection c b) = _
  simp only [classImageProjection, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, ClassImage.encoder_at, ClassImage.decoder_at]

variable {M D : PRAModel} {x : M.V} {pt : D.V}
variable {E e d D0 l l₁ l₂ r R k a I j p t v K L N U : PTm 1}
variable {F χ : PTm 2} {b c : ClassImage} {P : OrderProgram}
variable {A : TraceOrder 1} {G : RowGenerator 1}

/-- Exact Lagrange divisibility `b.card ∣ c.card` whenever `c` refines `b` on the same order. -/
theorem ClassImage.ProductCongruence.dvd_card_of_refines
    (congC : c.ProductCongruence M x k)
    (congB : b.ProductCongruence M x k)
    (hE : c.E = b.E) (he : c.e = b.e) (hd : c.d = b.d) (hD : c.D = b.D)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (pres : ClassPresentations M x b.E b.e b.d b.D k)
    (refines : ∀ {u w : PTm 1}, b.Live M x u → b.Live M x w →
      (c.label u ≐ c.label w) ∈ theory M x → (b.label u ≐ b.label w) ∈ theory M x) :
    dvd b.card c.card ∈ theory M x := by
  have ordC : orderData c.E c.e c.d c.D ∈ theory M x := by
    rw [hE, he, hd, hD]; exact ord
  have presC : ClassPresentations M x c.E c.e c.d c.D k := by
    rw [hE, he, hd, hD]; exact pres
  have lawC := congC.completion ordC presC
  have lawB := congB.completion ord pres
  let f := classImageProjection c b
  have hf : boundedInto f c.card b.card (var 0) ∈ theory M x := by
    unfold boundedInto
    refine (bounded_test_iff M x
      (lt (inst2 f (var 0) (Syn.shift (var 0))) (Syn.shift b.card))
      (.qf trivial) c.card).mpr ?_
    intro i hi
    simp only [subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    rw [show inst2 f i (var 0) = b.label (c.decode i) from classImageProjection_at c b i]
    have hl := (ClassImage.at_index (d := c) ordC hi).1
    have hlb : b.Live M x (c.decode i) := by
      change (classBit b.E b.e b.d b.D (c.decode i) ≐ one) ∈ theory M x
      rw [← hE, ← he, ← hd, ← hD]; exact hl
    exact ClassImage.in_range (d := b) ord hlb
  have named : ∀ idx : PTm 1, lt idx b.card ∈ theory M x →
      hasLabel f c.card (var 0) idx ∈ theory M x := by
    intro idx hidx
    obtain ⟨hdu, hlu⟩ := ClassImage.at_index (d := b) ord hidx
    have hduC : c.Live M x (b.decode idx) := by
      change (classBit c.E c.e c.d c.D (b.decode idx) ≐ one) ∈ theory M x
      rw [hE, he, hd, hD]; exact hdu
    have hi : lt (c.label (b.decode idx)) c.card ∈ theory M x :=
      ClassImage.in_range (d := c) ordC hduC
    obtain ⟨hdi, hli⟩ := ClassImage.at_index (d := c) ordC hi
    have hdiB : b.Live M x (c.decode (c.label (b.decode idx))) := by
      change (classBit b.E b.e b.d b.D (c.decode (c.label (b.decode idx))) ≐ one) ∈ theory M x
      rw [← hE, ← he, ← hd, ← hD]; exact hdi
    have href := refines hdiB hdu hli
    have heq : (inst2 f (c.label (b.decode idx)) (var 0) ≐ idx) ∈ theory M x := by
      rw [classImageProjection_at]
      exact ipra_fact [href, hlu] => href.eqTrans hlu
    exact ipra_fact [hi, heq] => hasLabel_of_eq f hi heq
  have real : realizes (c.completionOp k) f (b.completionOp k) c.card (var 0) (var 0)
      ∈ theory M x := by
    unfold realizes realizesRow
    let zT : PTm 3 := inst3 (c.completionOp k) (var 1) (var 0) (var 2)
    let φ : Fm PTm 3 :=
      lt zT (Syn.shift (Syn.shift c.card)) ⋏
        (inst2 f zT (var 2) ≐
          inst3 (b.completionOp k) (inst2 f (var 1) (var 2)) (inst2 f (var 0) (var 2)) (var 2))
    refine (bounded_pair_iff M x φ ⟨trivial, trivial⟩ c.card c.card).mpr ?_
    intro i i' hi hi'
    have h1 : Syn.subst (Syn.inst i') (Syn.up (Syn.inst i) (1 : Fin 3)) = i := by
      change Syn.subst (Syn.inst i') (Syn.shift i) = i
      exact Syn.subst_inst_shift i' i
    have h2 : Syn.subst (Syn.inst i') (Syn.up (Syn.inst i) (2 : Fin 3)) = var 0 := by
      change Syn.subst (Syn.inst i') (Syn.shift (var 0)) = var 0
      exact Syn.subst_inst_shift i' (var 0)
    have hsub : (φ.subst (Syn.up (Syn.inst i))).subst (Syn.inst i') =
        (lt (inst3 (c.completionOp k) i i' (var 0)) c.card ⋏
          (inst2 f (inst3 (c.completionOp k) i i' (var 0)) (var 0) ≐
            inst3 (b.completionOp k) (inst2 f i (var 0)) (inst2 f i' (var 0)) (var 0))) := by
      simp only [φ, zT, Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst2, subst_inst3,
        Syn.subst_var, Syn.up_zero, Syn.subst_up_shift, Syn.subst_inst_shift, Syn.inst_zero,
        h1, h2]
    rw [hsub]
    have hstepC := (congC.completionOp_step ordC presC hi hi').1
    have hdi := (ClassImage.at_index (d := c) ordC hi).1
    have hdi' := (ClassImage.at_index (d := c) ordC hi').1
    have hdiB : b.Live M x (c.decode i) := by
      change (classBit b.E b.e b.d b.D (c.decode i) ≐ one) ∈ theory M x
      rw [← hE, ← he, ← hd, ← hD]; exact hdi
    have hdi'B : b.Live M x (c.decode i') := by
      change (classBit b.E b.e b.d b.D (c.decode i') ≐ one) ∈ theory M x
      rw [← hE, ← he, ← hd, ← hD]; exact hdi'
    let prod := b.times k (c.decode i) (c.decode i')
    let inv := classInverse b.E b.e b.d b.D k prod
    have hprod : b.Live M x prod := pres.active ord hdiB hdi'B
    have hinv : b.Live M x inv := pres.classInverse_active ord hprod
    have hrel : (b.times k (b.times k (c.decode i) (c.decode i')) inv ≐ b.principal)
        ∈ theory M x :=
      pres.times_classInverse_right ord hprod
    have hinv_eq : (inst3 (c.completionOp k) i i' (var 0) ≐ c.label inv) ∈ theory M x := by
      rw [c.completionOp_at]
      have : classInverse c.E c.e c.d c.D k (c.times k (c.decode i) (c.decode i')) = inv := by
        simp only [inv, prod, ClassImage.times, hE, he, hd, hD]
      rw [this]
      exact of_derivation .nil (.eqRefl _)
    have hdz := (ClassImage.at_index (d := c) ordC hstepC).1
    have hdzB : b.Live M x (c.decode (inst3 (c.completionOp k) i i' (var 0))) := by
      change (classBit b.E b.e b.d b.D (c.decode (inst3 (c.completionOp k) i i' (var 0))) ≐ one)
        ∈ theory M x
      rw [← hE, ← he, ← hd, ← hD]; exact hdz
    have hcz : (c.label (c.decode (inst3 (c.completionOp k) i i' (var 0))) ≐ c.label inv)
        ∈ theory M x := by
      have h1' := (ClassImage.at_index (d := c) ordC hstepC).2
      exact ipra_fact [h1', hinv_eq] => h1'.eqTrans hinv_eq
    have href := refines hdzB hinv hcz
    have hmul := congB.completionOp_mul_inv ord pres hdiB hdi'B hinv hrel
    refine mem_and_iff.mpr ⟨hstepC, ?_⟩
    rw [classImageProjection_at, classImageProjection_at, classImageProjection_at]
    exact ipra_fact [href, hmul] => href.eqTrans hmul
  exact dvd_size_of_completion_model (c.completionOp k) f (b.completionOp k)
    lawC hf named lawB real

/-- Every `ClassImage` with a `ProductCongruence` on an order `P` has cardinality
dividing `P.classNumber`. -/
theorem ClassImage.ProductCongruence.card_dvd_classNumber
    (cong : b.ProductCongruence M x k)
    (hE : b.E = P.E) (he : b.e = P.e) (hd : b.d = P.d) (hD : b.D = P.D)
    (ord : orderData P.E P.e P.d P.D ∈ theory M x)
    (pres : ClassPresentations M x P.E P.e P.d P.D k) :
    dvd b.card P.classNumber ∈ theory M x := by
  have ordB : orderData b.E b.e b.d b.D ∈ theory M x := by
    rw [hE, he, hd, hD]; exact ord
  have presB : ClassPresentations M x b.E b.e b.d b.D k := by
    rw [hE, he, hd, hD]; exact pres
  refine ClassImage.ProductCongruence.dvd_card_of_refines
    (OrderProgram.classes_congruence (p := P) ord k)
    cong hE.symm he.symm hd.symm hD.symm ordB presB ?_
  intro u w hu hw heq
  have huP : P.Active M x u := by
    change (classBit P.E P.e P.d P.D u ≐ one) ∈ theory M x
    rw [← hE, ← he, ← hd, ← hD]; exact hu
  have hwP : P.Active M x w := by
    change (classBit P.E P.e P.d P.D w ≐ one) ∈ theory M x
    rw [← hE, ← he, ← hd, ← hD]; exact hw
  exact b.label_congr ((OrderProgram.class_eq_iff (p := P) ord huP hwP).mp heq)

/-- For any tag congruence `F` on `P`, `(P.values F).card ∣ P.classNumber`. -/
theorem OrderProgram.values_card_dvd_classNumber
    (ord : orderData P.E P.e P.d P.D ∈ theory M x)
    (pres : ClassPresentations M x P.E P.e P.d P.D k)
    (tag : ClassImage.TagCongruence M x P.E P.e P.d P.D k F) :
    dvd (P.values F).card P.classNumber ∈ theory M x :=
  ClassImage.ProductCongruence.card_dvd_classNumber
    (OrderProgram.values_congruence (p := P) ord pres tag)
    rfl rfl rfl rfl ord pres

/-- Modulus invariance of `classResidueTag`: any two presentation moduli divisible by `r`
yield the exact same `NormTag` value on every active class `a`. -/
theorem NormTag.classResidueTag_congr_modulus
    (t : NormTag M x E d r F)
    (ord : orderData E e d D0 ∈ theory M x)
    (pres₁ : ClassPresentations M x E e d D0 l₁)
    (pres₂ : ClassPresentations M x E e d D0 l₂)
    (hr₁ : dvd r l₁ ∈ theory M x) (hr₂ : dvd r l₂ ∈ theory M x)
    (ha : (classBit E e d D0 a ≐ one) ∈ theory M x) :
    (inst2 (classResidueTag E e d D0 l₁ F) a (var 0) ≐
      inst2 (classResidueTag E e d D0 l₂ F) a (var 0)) ∈ theory M x := by
  rw [classResidueTag_at, classResidueTag_at]
  let A := classBasis d D0 a
  have fullA := ipra_fact [ord, ha] => (class_entry ord ha).andE₂.andE₁
  have hidx := ipra_fact [ha] => (classBit_spec ha).andE₂
  have p₂ := pres₂.read ha
  let z₂ : InIdeal M x A d (presentationX E e d A l₂) := ⟨p₂.integral.1, p₂.member⟩
  have hnm₁ : ElementNorm M x E d
      (classCofactor E e d D0 l₁ a * classRelativeSize E e d D0 l₂ a) :=
    (pres₁.norm_member ord fullA z₂).congr (by
      ipra_derive [hidx]
      refine congrMul ?_ (.eqRefl _)
      ipra_rw [hidx] using [subst_classCofactor])
  have hnm₂ : ElementNorm M x E d
      (classCofactor E e d D0 l₂ a * classRelativeSize E e d D0 l₂ a) :=
    (pres₂.norm_pair ord ha).1
  exact t.compare (pres₁.coprime ord ha hr₁).1 (pres₂.coprime ord ha hr₂).1
    (pres₂.coprime ord ha hr₂).2 hnm₁ hnm₂

-- ============================================================================
-- Section 2: Euler sum annihilation and exact subgroup divisibility
-- ============================================================================

/-- Euler sum annihilation on any `OnClasses` character: for every index `i < b.card`,
`R ∣ b.card * χ(i)`. -/
theorem OnClasses.dvd_card_mul_at_index
    (hom : OnClasses D pt b k χ R)
    (ord : orderData b.E b.e b.d b.D ∈ theory D pt)
    (pres : ClassPresentations D pt b.E b.e b.d b.D k)
    (cong : b.ProductCongruence D pt k)
    (hR : le one R ∈ theory D pt)
    {i : PTm 1} (hi : lt i b.card ∈ theory D pt) :
    dvd R (b.card * inst2 χ i (var 0)) ∈ theory D pt := by
  let N := b.card
  let T := b.completionOp k
  let S := ap2 (sumF χ) N (var 0)
  have lawT := cong.completion ord pres
  have hrow_dvd : ∀ m : PTm 1, lt m N ∈ theory D pt →
      dvd R (N * inst2 χ m (var 0) + (S + S)) ∈ theory D pt := by
    intro m hm
    let C := inst2 χ m (var 0)
    let param := pairT C (pairT (var 0) (pairT (pairT m (var 0)) (var 0)))
    let H := affinePairSummand χ (compSummand χ (rowMove T))
    have hsum_dvd : dvd R (ap2 (sumF H) N param) ∈ theory D pt := by
      have hall : Fm.all (lt (var 0) (Syn.shift N) ⟶
          dvd (Syn.shift R) (inst2 H (var 0) (Syn.shift param))) ∈ theory D pt := by
        refine (bounded_test_iff D pt
          (dvd (Syn.shift R) (inst2 H (var 0) (Syn.shift param)))
          (.qf trivial) N).mpr ?_
        intro q hq
        simp only [dvd, rem, Fm.subst_eq, subst_ap2, subst_inst2,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero]
        have hdm := (ClassImage.at_index (d := b) ord hm).1
        have hdq := (ClassImage.at_index (d := b) ord hq).1
        have hcm : lt C R ∈ theory D pt := by
          have hr := hom.reduced hdm
          have heq := (ClassImage.at_index (d := b) ord hm).2
          exact ipra_fact [hr, heq] => lt_congr (congrInst2 χ heq (.eqRefl _)) (.eqRefl R) hr
        have hcq : lt (inst2 χ q (var 0)) R ∈ theory D pt := by
          have hr := hom.reduced hdq
          have heq := (ClassImage.at_index (d := b) ord hq).2
          exact ipra_fact [hr, heq] => lt_congr (congrInst2 χ heq (.eqRefl _)) (.eqRefl R) hr
        have hcomp := hom.compatible_of_bound ord pres
          (L := fun _ _ idx => lt idx b.card ∈ theory D pt) (fun h => h)
          (r := zero) (s := zero) (X := zero) (Y := zero) (i := m) (j := q) hm hq
        have hH_at : (inst2 H q param ≐
            C + (inst2 χ q (var 0) + inst2 χ (inst3 T m q (var 0)) (var 0))) ∈ theory D pt := by
          ipra_derive []
          refine (affinePairSummand_at χ (compSummand χ (rowMove T)) C (var 0)
            (pairT (pairT m (var 0)) (var 0)) q).eqTrans ?_
          refine congrAdd (.eqRefl C) (congrAdd (.eqRefl _) ?_)
          exact (compSummand_at χ (rowMove T) (pairT m (var 0)) (var 0) q).eqTrans
            (congrInst2 χ (rowMove_at T m (var 0) q) (.eqRefl _))
        ipra_derive [hR, hcm, hcq, hcomp, hH_at]
        have hposR := Common.pos_of_one_le hR
        have hrm := (Division.div_mod_of_lt hposR hcm).andE₂
        have hrq := (Division.div_mod_of_lt hposR hcq).andE₂
        have hbal := cyclicCompletionOp_balance hR C (inst2 χ q (var 0))
        let w := quo (monus (R + R) (rem C R + rem (inst2 χ q (var 0)) R)) R
        have h1 := hH_at.eqTrans
          (congrAdd (.eqRefl C) (congrAdd (.eqRefl (inst2 χ q (var 0))) hcomp))
        have h2 := h1.eqTrans (congrAdd hrm.eqSymm (congrAdd hrq.eqSymm (.eqRefl _)))
        have h3 := (congrAdd h2 (.eqRefl (R * w))).eqTrans
          ((congrAdd (add_assoc (rem C R) (rem (inst2 χ q (var 0)) R)
            (inst3 cyclicCompletionOp C (inst2 χ q (var 0)) R)).eqSymm (.eqRefl (R * w))).eqTrans
            hbal)
        refine (Division.rem_add_mul (inst2 H q param) R w).eqSymm.eqTrans ?_
        refine (rem_of_eq h3).eqTrans ?_
        refine (rem_of_eq (y := zero + R * two) (by ipra_ring)).eqTrans ?_
        exact (Division.rem_add_mul zero R two).eqTrans (rem_zero R)
      exact ipra_fact [hall] => dvd_sum_of_bounded H hall
    have hsum_eq : (ap2 (sumF H) N param ≐ N * C + (S + S)) ∈ theory D pt := by
      have hlin := of_derivation (M := D) (x := pt) .nil
        (sum_affinePairSummand χ (compSummand χ (rowMove T)) N C (var 0)
          (pairT (pairT m (var 0)) (var 0)))
      have hperm := ipra_fact [lawT, hm] => sum_rowMove_eq T χ (var 0) lawT hm
      exact ipra_fact [hlin, hperm] => hlin.eqTrans (congrAdd (.eqRefl _) (congrAdd (.eqRefl _) hperm))
    exact ipra_fact [hsum_dvd, hsum_eq] => (rem_of_eq hsum_eq.eqSymm).eqTrans hsum_dvd
  have h1 : le one N ∈ theory D pt := ipra_fact [ord] => ClassImage.card_pos (b := b) ord
  have h0_lt : lt zero N ∈ theory D pt :=
    ipra_fact [h1] => le_trans (Order.succ_le_succ (zero_le zero)) h1
  have hS_dvd : dvd R (S + S) ∈ theory D pt := by
    have h0 := hrow_dvd zero h0_lt
    have hz := hom.zeroχ
    exact ipra_fact [h0, hz] =>
      (rem_of_eq ((zero_add (S + S)).eqSymm.eqTrans
        (congrAdd ((congrMul (.eqRefl N) hz).eqTrans (mul_zero N)).eqSymm (.eqRefl _)))).eqTrans h0
  have hi_dvd := hrow_dvd i hi
  exact ipra_fact [hR, hS_dvd, hi_dvd] => dvd_of_dvd_add_right hR hS_dvd hi_dvd

/-- For every active class `a`, `R ∣ b.card * χ(b.label a)`. -/
theorem OnClasses.dvd_card_mul_read
    (hom : OnClasses D pt b k χ R)
    (ord : orderData b.E b.e b.d b.D ∈ theory D pt)
    (pres : ClassPresentations D pt b.E b.e b.d b.D k)
    (cong : b.ProductCongruence D pt k)
    (hR : le one R ∈ theory D pt)
    (ha : b.Live D pt a) :
    dvd R (b.card * inst2 χ (b.label a) (var 0)) ∈ theory D pt :=
  hom.dvd_card_mul_at_index ord pres cong hR (ClassImage.in_range (d := b) ord ha)

/-- Exact Lagrange divisibility `addOrder R (χ(b.label a)) ∣ b.card` for any active class `a`. -/
theorem OnClasses.addOrder_dvd_card
    (hom : OnClasses D pt b k χ R)
    (ord : orderData b.E b.e b.d b.D ∈ theory D pt)
    (pres : ClassPresentations D pt b.E b.e b.d b.D k)
    (cong : b.ProductCongruence D pt k)
    (hR : le one R ∈ theory D pt)
    (ha : b.Live D pt a) :
    dvd (addOrder R (inst2 χ (b.label a) (var 0))) b.card ∈ theory D pt := by
  have hd := hom.dvd_card_mul_read ord pres cong hR ha
  exact ipra_fact [hR, hd] => dvd_addOrder_of_dvd_mul hR hd

/-- `(characterValues P l F).card ∣ P.enlarged.classNumber`. -/
theorem CyclicNormCharacter.card_dvd_enlarged_classNumber
    (hom : CyclicNormCharacter D pt P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (pres : ClassPresentations D pt P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D pt) :
    dvd (characterValues P l F).card P.enlarged.classNumber ∈ theory D pt := by
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D pt :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  exact ClassImage.ProductCongruence.card_dvd_classNumber
    (hom.values_productCongruence ord pres hr) rfl rfl rfl rfl ordE pres

/-- Canonical-modulus version of `CyclicNormCharacter.card_dvd_enlarged_classNumber`. -/
theorem CyclicNormCharacter.card_dvd_enlarged_classNumber_canonical
    (hom : CyclicNormCharacter D pt P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hr1 : le one r ∈ theory D pt) :
    dvd (characterValues P (canonicalCharacterModulus P r) F).card P.enlarged.classNumber
      ∈ theory D pt :=
  hom.card_dvd_enlarged_classNumber ord (OrderProgram.enlarged_multiple (p := P) ord hr1)
    (of_derivation .nil (dvd_of_multiple (.eqRefl _)))

/-- Exact subgroup divisibility `addOrder R (χ(a)) ∣ (characterValues P l F).card`. -/
theorem CyclicNormCharacter.addOrder_dvd_card
    (hom : CyclicNormCharacter D pt P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (pres : ClassPresentations D pt P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D pt)
    (ha : P.enlarged.Active D pt a) :
    dvd (addOrder R (inst2 (characterReader P l F) ((characterValues P l F).label a) (var 0)))
      (characterValues P l F).card ∈ theory D pt := by
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D pt :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  exact (hom.onEnlargedValues ord pres hr).addOrder_dvd_card ordE pres
    (hom.values_productCongruence ord pres hr) hom.posR ha

/-- Exact Lagrange chain `addOrder R (χ(a)) ∣ P.enlarged.classNumber`. -/
theorem CyclicNormCharacter.addOrder_dvd_enlarged_classNumber
    (hom : CyclicNormCharacter D pt P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (pres : ClassPresentations D pt P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D pt)
    (ha : P.enlarged.Active D pt a) :
    dvd (addOrder R (inst2 (characterReader P l F) ((characterValues P l F).label a) (var 0)))
      P.enlarged.classNumber ∈ theory D pt := by
  have h1 := hom.addOrder_dvd_card ord pres hr ha
  have h2 := hom.card_dvd_enlarged_classNumber ord pres hr
  exact ipra_fact [h1, h2] => dvd_trans_all h1 h2

/-- `R ∣ P.enlarged.classNumber * χ(a)` for every active class `a`. -/
theorem CyclicNormCharacter.dvd_enlarged_classNumber_mul_read
    (hom : CyclicNormCharacter D pt P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (pres : ClassPresentations D pt P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D pt)
    (ha : P.enlarged.Active D pt a) :
    dvd R (P.enlarged.classNumber *
      inst2 (characterReader P l F) ((characterValues P l F).label a) (var 0)) ∈ theory D pt := by
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D pt :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  have h1 := (hom.onEnlargedValues ord pres hr).dvd_card_mul_read ordE pres
    (hom.values_productCongruence ord pres hr) hom.posR ha
  have h2 := hom.card_dvd_enlarged_classNumber ord pres hr
  exact ipra_fact [h1, h2] =>
    dvd_trans_all h1
      (dvd_of_multiple (k := quo P.enlarged.classNumber (characterValues P l F).card)
        ((congrMul (factor_of_dvd h2) (.eqRefl _)).eqTrans (by ipra_ring)))

/-- `R ∣ P.enlarged.classNumber * F(weight I P.enlarged.d)` for every coprime full ideal `I`. -/
theorem CyclicNormCharacter.dvd_enlarged_classNumber_mul_of_fullIdeal
    (hom : CyclicNormCharacter D pt P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (pres : ClassPresentations D pt P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D pt)
    (hI : fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D pt)
    (hcop_r : (gcd r (weight I P.enlarged.d) ≐ one) ∈ theory D pt) :
    dvd R (P.enlarged.classNumber * inst2 F (weight I P.enlarged.d) (var 0)) ∈ theory D pt := by
  obtain ⟨ha, hval⟩ := hom.reader_of_fullIdeal ord pres hr hI hcop_r
  have hd := hom.dvd_enlarged_classNumber_mul_read ord pres hr ha
  exact ipra_fact [hd, hval] => (rem_of_eq (congrMul (.eqRefl _) hval.eqSymm)).eqTrans hd

/-- Exact class-number divisibility `R ∣ P.enlarged.classNumber` whenever some coprime full
ideal `I` achieves a character value coprime to `R`. -/
theorem CyclicNormCharacter.dvd_enlarged_classNumber_of_coprime_fullIdeal
    (hom : CyclicNormCharacter D pt P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (pres : ClassPresentations D pt P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D pt)
    (hI : fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D pt)
    (hcop_r : (gcd r (weight I P.enlarged.d) ≐ one) ∈ theory D pt)
    (hcop_R : (gcd R (inst2 F (weight I P.enlarged.d) (var 0)) ≐ one) ∈ theory D pt) :
    dvd R P.enlarged.classNumber ∈ theory D pt := by
  have hd := hom.dvd_enlarged_classNumber_mul_of_fullIdeal ord pres hr hI hcop_r
  exact ipra_fact [hcop_R, hd] => Gcd.gauss hcop_R (dvd_congr (mul_comm _ _) hd)

-- ============================================================================
-- Section 3: Class-number `p`-valuation tower collapse for `primePowerCharTag`
-- ============================================================================

/-- `1 ≤ P.enlarged.classNumber` for any valid order program `P`. -/
theorem OrderProgram.enlarged_classNumber_one_le
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt) :
    le one P.enlarged.classNumber ∈ theory D pt := by
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D pt :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  exact ipra_fact [ordE] => ClassImage.card_pos (b := P.enlarged.classes) ordE

/-- Tower collapse on coprime full ideals: if `primePowerModulus p (v_p(h_P) + t) ∣ K`
for an integral cycle of period `K`, then `primePowerChar p t` vanishes on every
coprime full ideal `I` of `P.enlarged`. -/
theorem integralCycle_primePowerChar_eq_zero_above_classNumber_val_of_fullIdeal
    (ordP : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hK : le one K ∈ theory D pt)
    (hcyc : integralCycle P.E P.e U P.d K ∈ theory D pt)
    (hp : prime p ∈ theory D pt)
    (hdvd : dvd (primePowerModulus p (val p P.enlarged.classNumber + t)) K ∈ theory D pt)
    (hI : fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D pt)
    (hcop : (gcd p (weight I P.enlarged.d) ≐ one) ∈ theory D pt) :
    (primePowerChar p t (weight I P.enlarged.d) ≐ zero) ∈ theory D pt := by
  let s := val p P.enlarged.classNumber + t
  let rs := primePowerModulus p s
  let ls := canonicalCharacterModulus P rs
  have hrs1 : le one rs ∈ theory D pt := ipra_fact [hp] => primePowerModulus_one_le hp
  have pres := OrderProgram.enlarged_multiple (p := P) ordP hrs1
  have hrs_dvd : dvd rs ls ∈ theory D pt := of_derivation .nil (dvd_of_multiple (.eqRefl _))
  have hom := integralCycle_primePowerCharTag_cyclicNormCharacter P ordP hK hcyc hp hdvd
  have hcop_rs : (gcd rs (weight I P.enlarged.d) ≐ one) ∈ theory D pt :=
    ipra_fact [hcop] => coprime_primePowerModulus_of_coprime_prime hcop
  have hd := hom.dvd_enlarged_classNumber_mul_of_fullIdeal ordP pres hrs_dvd hI hcop_rs
  rw [primePowerCharTag_at] at hd
  have hH1 := OrderProgram.enlarged_classNumber_one_le ordP
  exact ipra_fact [hp, hH1, hcop, hd] =>
    primePowerChar_eq_zero_of_dvd_val_add_mul hp hH1 hcop hd

/-- Tower collapse on all active-class labels at the canonical level-`t` modulus
`l_t := canonicalCharacterModulus P (primePowerModulus p t)`. -/
theorem integralCycle_primePowerChar_reader_eq_zero_above_classNumber_val
    (ordP : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hK : le one K ∈ theory D pt)
    (hcyc : integralCycle P.E P.e U P.d K ∈ theory D pt)
    (hp : prime p ∈ theory D pt)
    (hdvd : dvd (primePowerModulus p (val p P.enlarged.classNumber + t)) K ∈ theory D pt)
    (hj : let lt' := canonicalCharacterModulus P (primePowerModulus p t)
          lt j (characterValues P lt' (primePowerCharTag p t)).card ∈ theory D pt) :
    let lt' := canonicalCharacterModulus P (primePowerModulus p t)
    (inst2 (characterReader P lt' (primePowerCharTag p t)) j (var 0) ≐ zero) ∈ theory D pt := by
  let H := P.enlarged.classNumber
  let s := val p H + t
  let rt := primePowerModulus p t
  let rs := primePowerModulus p s
  let lt' := canonicalCharacterModulus P rt
  let ls := canonicalCharacterModulus P rs
  let Ft := primePowerCharTag p t
  let Fs := primePowerCharTag p s
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D pt :=
    ipra_fact [ordP] => OrderProgram.enlarged_data (p := P) ordP
  have hrt1 : le one rt ∈ theory D pt := ipra_fact [hp] => primePowerModulus_one_le hp
  have hrs1 : le one rs ∈ theory D pt := ipra_fact [hp] => primePowerModulus_one_le hp
  have pres_t := OrderProgram.enlarged_multiple (p := P) ordP hrt1
  have pres_s := OrderProgram.enlarged_multiple (p := P) ordP hrs1
  have hrt_t : dvd rt lt' ∈ theory D pt := of_derivation .nil (dvd_of_multiple (.eqRefl _))
  have hrs_s : dvd rs ls ∈ theory D pt := of_derivation .nil (dvd_of_multiple (.eqRefl _))
  have hrt_rs : dvd rt rs ∈ theory D pt :=
    of_derivation .nil (dvd_primePowerModulus_of_le (le_of_eq_add (d := val p H) (add_comm (val p H) t)))
  have hrt_s : dvd rt ls ∈ theory D pt := ipra_fact [hrt_rs, hrs_s] => dvd_trans_all hrt_rs hrs_s
  have hom_s := integralCycle_primePowerCharTag_cyclicNormCharacter P ordP hK hcyc hp hdvd
  have hom_t := integralCycle_primePowerCharTag_cyclicNormCharacter P ordP hK hcyc hp
    (ipra_fact [hrt_rs, hdvd] => dvd_trans_all hrt_rs hdvd)
  obtain ⟨ha, _⟩ := ClassImage.at_index (d := characterValues P lt' Ft) ordE hj
  have hread_t := OrderProgram.image_read (p := P.enlarged) ordE (characterResidueTag P lt' Ft) ha
  have hread_j : (inst2 (characterReader P lt' Ft) j (var 0) ≐
      inst2 (characterResidueTag P lt' Ft) ((characterValues P lt' Ft).decode j) (var 0))
      ∈ theory D pt := by
    change (inst2 (P.enlarged.imageReader (characterResidueTag P lt' Ft)) j (var 0) ≐ _)
      ∈ theory D pt
    rw [OrderProgram.image_at P.enlarged (characterResidueTag P lt' Ft) j]
    exact of_derivation .nil (.eqRefl _)
  have hmod_eq := NormTag.classResidueTag_congr_modulus hom_t.toNormTag ordE pres_t pres_s hrt_t hrt_s ha
  let a := (characterValues P lt' Ft).decode j
  let u := classCofactor P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ls a
  have hres_t_eq : (inst2 (characterResidueTag P lt' Ft) a (var 0) ≐
      primePowerChar p t u) ∈ theory D pt := by
    have h1 := hmod_eq
    have hrhs :
        inst2 (classResidueTag P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D
          (rs * classDenominator P.enlarged.d P.enlarged.D) (primePowerCharTag p t))
          ((characterValues P lt' Ft).decode j) (var 0) =
        primePowerChar p t u := by
      rw [classResidueTag_at, primePowerCharTag_at]; rfl
    rw [hrhs] at h1
    exact h1
  have hds := hom_s.dvd_enlarged_classNumber_mul_read ordP pres_s hrs_s ha
  have hread_s := OrderProgram.image_read (p := P.enlarged) ordE (characterResidueTag P ls Fs) ha
  have hres_s_eq : (inst2 (characterReader P ls Fs) ((characterValues P ls Fs).label a) (var 0) ≐
      primePowerChar p s u) ∈ theory D pt := by
    have h1 := hread_s
    change (_ ≐ inst2 (classResidueTag P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ls Fs) a (var 0))
      ∈ theory D pt at h1
    rw [classResidueTag_at, primePowerCharTag_at] at h1
    exact h1
  have hd_u : dvd (pw p s) (H * primePowerChar p s u) ∈ theory D pt :=
    ipra_fact [hds, hres_s_eq] => (rem_of_eq (congrMul (.eqRefl H) hres_s_eq.eqSymm)).eqTrans hds
  have hcop_u : (gcd p u ≐ one) ∈ theory D pt := by
    have hc := (pres_s.coprime ordE ha hrs_s).1
    exact ipra_fact [hc] =>
      ModularArithmetic.coprime_prime_of_coprime_primePowerModulus (s := s) hc
  have hH1 := OrderProgram.enlarged_classNumber_one_le ordP
  have hz : (primePowerChar p t u ≐ zero) ∈ theory D pt :=
    ipra_fact [hp, hH1, hcop_u, hd_u] =>
      primePowerChar_eq_zero_of_dvd_val_add_mul hp hH1 hcop_u hd_u
  exact ipra_fact [hread_j, hres_t_eq, hz] => hread_j.eqTrans (hres_t_eq.eqTrans hz)

/-- The level-`t` prime-power character image collapses to cardinality `1` whenever
`primePowerModulus p (v_p(h_P) + t) ∣ K`. -/
theorem integralCycle_primePowerChar_card_eq_one_above_classNumber_val
    (ordP : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hK : le one K ∈ theory D pt)
    (hcyc : integralCycle P.E P.e U P.d K ∈ theory D pt)
    (hp : prime p ∈ theory D pt)
    (hdvd : dvd (primePowerModulus p (val p P.enlarged.classNumber + t)) K ∈ theory D pt) :
    let lt' := canonicalCharacterModulus P (primePowerModulus p t)
    ((characterValues P lt' (primePowerCharTag p t)).card ≐ one) ∈ theory D pt := by
  let lt' := canonicalCharacterModulus P (primePowerModulus p t)
  let bt := characterValues P lt' (primePowerCharTag p t)
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D pt :=
    ipra_fact [ordP] => OrderProgram.enlarged_data (p := P) ordP
  have h1 : le one bt.card ∈ theory D pt :=
    ipra_fact [ordE] => ClassImage.card_pos (b := bt) ordE
  have hle1 : le bt.card one ∈ theory D pt := by
    rcases Foundations.GeneratedModels.mem_or_iff.mp
        (of_derivation (M := D) (x := pt) .nil (lt_or_le one bt.card)) with hlt1 | hle
    · have h0 : lt zero bt.card ∈ theory D pt :=
        ipra_fact [h1] => le_trans (Order.succ_le_succ (zero_le zero)) h1
      have h0z := integralCycle_primePowerChar_reader_eq_zero_above_classNumber_val
        ordP hK hcyc hp hdvd h0
      have h1z := integralCycle_primePowerChar_reader_eq_zero_above_classNumber_val
        ordP hK hcyc hp hdvd hlt1
      have heq : (inst2 (characterReader P lt' (primePowerCharTag p t)) one (var 0) ≐
          inst2 (characterReader P lt' (primePowerCharTag p t)) zero (var 0)) ∈ theory D pt :=
        ipra_fact [h1z, h0z] => h1z.eqTrans h0z.eqSymm
      have h10 := OrderProgram.image_injective (p := P.enlarged) ordE hlt1 h0 heq
      exact ipra_fact [h10] => .botE _ (succ_ne_zero h10)
    · exact hle
  exact ipra_fact [hle1, h1] => le_antisymm hle1 h1

/-- Contrapositive class-number `p`-valuation lower bound from an integral cycle:
if `primePowerModulus p (v + t) ∣ K` and some `p`-coprime full ideal `I` of `P.enlarged`
has `primePowerChar p t (weight I P.enlarged.d) ≠ 0`, then `v < v_p(h_P)` and
`p^(v + 1) ∣ h_P`. -/
theorem integralCycle_lt_val_classNumber_of_fullIdeal_char_ne_zero
    (ordP : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hK : le one K ∈ theory D pt)
    (hcyc : integralCycle P.E P.e U P.d K ∈ theory D pt)
    (hp : prime p ∈ theory D pt)
    (hdvd : dvd (primePowerModulus p (v + t)) K ∈ theory D pt)
    (hI : fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D pt)
    (hcop : (gcd p (weight I P.enlarged.d) ≐ one) ∈ theory D pt)
    (hne : neg (primePowerChar p t (weight I P.enlarged.d) ≐ zero) ∈ theory D pt) :
    lt v (val p P.enlarged.classNumber) ∈ theory D pt ∧
      dvd (pw p (succ v)) P.enlarged.classNumber ∈ theory D pt := by
  let s := v + t
  let rs := primePowerModulus p s
  let ls := canonicalCharacterModulus P rs
  have hrs1 : le one rs ∈ theory D pt := ipra_fact [hp] => primePowerModulus_one_le hp
  have pres := OrderProgram.enlarged_multiple (p := P) ordP hrs1
  have hrs_dvd : dvd rs ls ∈ theory D pt := of_derivation .nil (dvd_of_multiple (.eqRefl _))
  have hom := integralCycle_primePowerCharTag_cyclicNormCharacter P ordP hK hcyc hp hdvd
  have hcop_rs : (gcd rs (weight I P.enlarged.d) ≐ one) ∈ theory D pt :=
    ipra_fact [hcop] => coprime_primePowerModulus_of_coprime_prime hcop
  have hd := hom.dvd_enlarged_classNumber_mul_of_fullIdeal ordP pres hrs_dvd hI hcop_rs
  rw [primePowerCharTag_at] at hd
  have hH1 := OrderProgram.enlarged_classNumber_one_le ordP
  have hres := ipra_fact [hp, hH1, hcop, hd, hne] =>
    lt_val_of_dvd_mul_primePowerChar_ne_zero hp hH1 hcop hd hne
  exact mem_and_iff.mp hres

/-- Tower collapse on `(cyclotomicOrder L).enlarged` for any conductor `L`. -/
theorem Conductor.cyclotomicOrder_primePowerChar_eq_zero_above_classNumber_val
    (cL : Conductor D pt L)
    (hp : prime p ∈ theory D pt)
    (hdvd : dvd (primePowerModulus p (val p (cyclotomicOrder L).enlarged.classNumber + t)) L
      ∈ theory D pt)
    (hI : fullIdeal (cyclotomicOrder L).enlarged.E I (cyclotomicOrder L).enlarged.d
      ∈ theory D pt)
    (hcop : (gcd p (weight I (cyclotomicOrder L).enlarged.d) ≐ one) ∈ theory D pt) :
    (primePowerChar p t (weight I (cyclotomicOrder L).enlarged.d) ≐ zero) ∈ theory D pt := by
  have hL1 : le one L ∈ theory D pt := ipra_fact [h2 := cL.two_le] => le_trans Common.one_le_two h2
  have cyc := cL.primitive_cycle (of_derivation .nil (dvd_refl L))
  exact integralCycle_primePowerChar_eq_zero_above_classNumber_val_of_fullIdeal
    cL.cyclotomic_order hL1 cyc hp hdvd hI hcop

/-- Class-number `p`-valuation lower bound on `(cyclotomicOrder L).enlarged`. -/
theorem Conductor.cyclotomicOrder_lt_val_classNumber_of_fullIdeal_char_ne_zero
    (cL : Conductor D pt L)
    (hp : prime p ∈ theory D pt)
    (hdvd : dvd (primePowerModulus p (v + t)) L ∈ theory D pt)
    (hI : fullIdeal (cyclotomicOrder L).enlarged.E I (cyclotomicOrder L).enlarged.d
      ∈ theory D pt)
    (hcop : (gcd p (weight I (cyclotomicOrder L).enlarged.d) ≐ one) ∈ theory D pt)
    (hne : neg (primePowerChar p t (weight I (cyclotomicOrder L).enlarged.d) ≐ zero)
      ∈ theory D pt) :
    lt v (val p (cyclotomicOrder L).enlarged.classNumber) ∈ theory D pt ∧
      dvd (pw p (succ v)) (cyclotomicOrder L).enlarged.classNumber ∈ theory D pt := by
  have hL1 : le one L ∈ theory D pt := ipra_fact [h2 := cL.two_le] => le_trans Common.one_le_two h2
  have cyc := cL.primitive_cycle (of_derivation .nil (dvd_refl L))
  exact integralCycle_lt_val_classNumber_of_fullIdeal_char_ne_zero
    cL.cyclotomic_order hL1 cyc hp hdvd hI hcop hne

/-- `SplitFamily` tower collapse on coprime full ideals. -/
theorem SplitFamily.primePowerChar_eq_zero_above_classNumber_val
    (family : SplitFamily D pt N A G) (hN : le two N ∈ theory D pt)
    (hp : prime p ∈ theory D pt)
    (hdvd : let P := traceToOrderProgram A one
            dvd (primePowerModulus p (val p P.enlarged.classNumber + t)) N ∈ theory D pt)
    (hI : let P := traceToOrderProgram A one
          fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D pt)
    (hcop : let P := traceToOrderProgram A one
            (gcd p (weight I P.enlarged.d) ≐ one) ∈ theory D pt) :
    let P := traceToOrderProgram A one
    (primePowerChar p t (weight I P.enlarged.d) ≐ zero) ∈ theory D pt := by
  have hN1 : le one N ∈ theory D pt := ipra_fact [hN] => le_trans Common.one_le_two hN
  exact integralCycle_primePowerChar_eq_zero_above_classNumber_val_of_fullIdeal
    (traceToOrderProgram_mem_orderData family.index) hN1 (SplitFamily.integralCycle family hN)
    hp hdvd hI hcop

/-- `SplitFamily` tower collapse: the level-`t` character image collapses to size `1`. -/
theorem SplitFamily.primePowerChar_card_eq_one_above_classNumber_val
    (family : SplitFamily D pt N A G) (hN : le two N ∈ theory D pt)
    (hp : prime p ∈ theory D pt)
    (hdvd : let P := traceToOrderProgram A one
            dvd (primePowerModulus p (val p P.enlarged.classNumber + t)) N ∈ theory D pt) :
    let P := traceToOrderProgram A one
    let lt' := canonicalCharacterModulus P (primePowerModulus p t)
    ((characterValues P lt' (primePowerCharTag p t)).card ≐ one) ∈ theory D pt := by
  have hN1 : le one N ∈ theory D pt := ipra_fact [hN] => le_trans Common.one_le_two hN
  exact integralCycle_primePowerChar_card_eq_one_above_classNumber_val
    (traceToOrderProgram_mem_orderData family.index) hN1 (SplitFamily.integralCycle family hN)
    hp hdvd

/-- `SplitFamily` class-number `p`-valuation lower bound from any nonvanishing level-`t`
character value on a `p`-coprime full ideal. -/
theorem SplitFamily.lt_val_classNumber_of_fullIdeal_char_ne_zero
    (family : SplitFamily D pt N A G) (hN : le two N ∈ theory D pt)
    (hp : prime p ∈ theory D pt)
    (hdvd : dvd (primePowerModulus p (v + t)) N ∈ theory D pt)
    (hI : let P := traceToOrderProgram A one
          fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D pt)
    (hcop : let P := traceToOrderProgram A one
            (gcd p (weight I P.enlarged.d) ≐ one) ∈ theory D pt)
    (hne : let P := traceToOrderProgram A one
           neg (primePowerChar p t (weight I P.enlarged.d) ≐ zero) ∈ theory D pt) :
    let P := traceToOrderProgram A one
    lt v (val p P.enlarged.classNumber) ∈ theory D pt ∧
      dvd (pw p (succ v)) P.enlarged.classNumber ∈ theory D pt := by
  have hN1 : le one N ∈ theory D pt := ipra_fact [hN] => le_trans Common.one_le_two hN
  exact integralCycle_lt_val_classNumber_of_fullIdeal_char_ne_zero
    (traceToOrderProgram_mem_orderData family.index) hN1 (SplitFamily.integralCycle family hN)
    hp hdvd hI hcop hne

#print axioms classImageProjection_at
#print axioms ClassImage.ProductCongruence.dvd_card_of_refines
#print axioms ClassImage.ProductCongruence.card_dvd_classNumber
#print axioms OrderProgram.values_card_dvd_classNumber
#print axioms NormTag.classResidueTag_congr_modulus
#print axioms OnClasses.dvd_card_mul_at_index
#print axioms OnClasses.dvd_card_mul_read
#print axioms OnClasses.addOrder_dvd_card
#print axioms CyclicNormCharacter.card_dvd_enlarged_classNumber
#print axioms CyclicNormCharacter.card_dvd_enlarged_classNumber_canonical
#print axioms CyclicNormCharacter.addOrder_dvd_card
#print axioms CyclicNormCharacter.addOrder_dvd_enlarged_classNumber
#print axioms CyclicNormCharacter.dvd_enlarged_classNumber_mul_read
#print axioms CyclicNormCharacter.dvd_enlarged_classNumber_mul_of_fullIdeal
#print axioms CyclicNormCharacter.dvd_enlarged_classNumber_of_coprime_fullIdeal
#print axioms OrderProgram.enlarged_classNumber_one_le
#print axioms integralCycle_primePowerChar_eq_zero_above_classNumber_val_of_fullIdeal
#print axioms integralCycle_primePowerChar_reader_eq_zero_above_classNumber_val
#print axioms integralCycle_primePowerChar_card_eq_one_above_classNumber_val
#print axioms integralCycle_lt_val_classNumber_of_fullIdeal_char_ne_zero
#print axioms Conductor.cyclotomicOrder_primePowerChar_eq_zero_above_classNumber_val
#print axioms Conductor.cyclotomicOrder_lt_val_classNumber_of_fullIdeal_char_ne_zero
#print axioms SplitFamily.primePowerChar_eq_zero_above_classNumber_val
#print axioms SplitFamily.primePowerChar_card_eq_one_above_classNumber_val
#print axioms SplitFamily.lt_val_classNumber_of_fullIdeal_char_ne_zero

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
