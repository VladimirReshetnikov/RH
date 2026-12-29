import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CyclicAdditiveSubgroups
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiLargePrimeAndCoprimeBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicCharacterValuationBounds
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassResidueIndex

/-! # Exact cyclic character subgroup orders, represented quotients of order `R`, and large-prime forcing

Combines:
- `ModularArithmetic.CyclicAdditiveSubgroups` (`addOrder`, `addOrder_mul_rem_inj`, `addOrder_of_coprime`)
- `Voronoi.VoronoiLargePrimeAndCoprimeBounds` (`termBinaryBound`, `dvd_y_one_of_twistAgreement_large_prime`)
- `CyclicCharacterValuationBounds` (`CyclicNormCharacter`, `SplitFamily`)
- `RationalIntegralRepresentation.RationalClassResidueIndex` (`NormTag.index`, `NormTag.kernel`)

to prove:
1. Direct evaluation of `CyclicNormCharacter` residue tags and readers on arbitrary coprime
   `fullIdeal`s and `kernelAddress`es:
   - `CyclicNormCharacter.residue_of_fullIdeal`
   - `CyclicNormCharacter.reader_of_fullIdeal`
   - `CyclicNormCharacter.reader_of_kernel`
2. Primitive-recursive class power iteration `classPow` and exact subgroup-order bounds via
   `TermHull.term_induction` and `BoundedInjections.injection_le`:
   - `classPow`, `subst_classPow`, `classPow_zero`, `classPow_succ`
   - `OnClasses.classPow_live_and_read`, `OnClasses.addOrder_le_card`
   - `TraceOrder.representedQuotient_congr_order`
   - `CyclicNormCharacter.addOrder_le_card`
   - `CyclicNormCharacter.card_eq_of_coprime_active`
   - `CyclicNormCharacter.card_eq_of_coprime_fullIdeal`
   - `CyclicNormCharacter.representedQuotient_exact`
   - `CyclicNormCharacter.dvd_indexOrder_exact`
   - `CyclicNormCharacter.representedQuotient_of_fullIdeal`
   - `CyclicNormCharacter.dvd_indexOrder_of_fullIdeal`
   - `CyclicNormCharacter.primePower_representedQuotient_of_fullIdeal`
   - `CyclicNormCharacter.primePower_dvd_indexOrder_of_fullIdeal`
   - `CyclicNormCharacter.primePower_le_val_indexOrder_of_fullIdeal`
3. Single-large-prime (`k = 1`, `termBinaryBound N e < p`) `CyclicNormCharacter` and
   auxiliary-prime-free `SplitFamily` forcing:
   - `CyclicNormCharacter.dvd_y_one_of_twistAgreement_large_prime`
   - `SplitFamily.oddPrime_dvd_y_one_of_gt_binaryBound`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat subst_identityMat)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData RowGenerator)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (addOrder addOrder_mul_rem_inj addOrder_of_coprime subst_addOrder
   coprime_pow_of_prime_not_dvd primePowerCharTag primePowerModulus
   primePowerModulus_eq_pow_odd primePowerModulus_one_le)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val exponent_le_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
  (SplitFamily primeZeros termBinaryBound twistAgreement)
open LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors (multiplier)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.Combinatorics.TranslationLabels (subst_completion)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')
open LeanProofs.IPRA.Foundations.GeneratedModels (injection_le mem_and_iff of_derivation theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (term_induction)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs)

-- ============================================================================
-- Section 1: Evaluating `CyclicNormCharacter` on coprime ideals and kernels
-- ============================================================================

variable {D : PRAModel} {x : D.V} {P : OrderProgram} {r R l a I T m c : PTm 1} {F : PTm 2}
  {b : ClassImage} {k : PTm 1} {χ : PTm 2} {A : TraceOrder 1} {G : RowGenerator 1}

/-- The residue tag evaluates `F` on the norm `weight I P.enlarged.d` of any coprime full ideal `I`. -/
theorem CyclicNormCharacter.residue_of_fullIdeal
    (hom : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (pres : ClassPresentations D x P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D x)
    (hI : fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D x)
    (hcop : (gcd r (weight I P.enlarged.d) ≐ one) ∈ theory D x) :
    (inst2 (characterResidueTag P l F)
      (classIndex P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D I) (var 0) ≐
      inst2 F (weight I P.enlarged.d) (var 0)) ∈ theory D x := by
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D x :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  exact hom.toNormTag.index pres ordE hr hI hcop

/-- The class image reader evaluates `F` on the norm of any coprime full ideal `I`
and certifies that its class address is active in `P.enlarged`. -/
theorem CyclicNormCharacter.reader_of_fullIdeal
    (hom : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (pres : ClassPresentations D x P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D x)
    (hI : fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D x)
    (hcop : (gcd r (weight I P.enlarged.d) ≐ one) ∈ theory D x) :
    let cls := classIndex P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D I
    P.enlarged.Active D x cls ∧
      (inst2 (characterReader P l F) ((characterValues P l F).label cls) (var 0) ≐
        inst2 F (weight I P.enlarged.d) (var 0)) ∈ theory D x := by
  intro cls
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D x :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  have ha : P.enlarged.Active D x cls :=
    ipra_fact [ordE, hI] => (class_list ordE hI).andE₂.andE₁
  have rd := OrderProgram.image_read (p := P.enlarged) ordE (characterResidueTag P l F) ha
  have res := hom.residue_of_fullIdeal ord pres hr hI hcop
  exact ⟨ha, ipra_fact [rd, res] => rd.eqTrans res⟩

/-- The class image reader evaluates `F` on the kernel degree of any coprime kernel ideal
and certifies that its `kernelAddress` is active in `P.enlarged`. -/
theorem CyclicNormCharacter.reader_of_kernel
    (hom : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (pres : ClassPresentations D x P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D x)
    (it : integerRect T P.enlarged.d one ∈ theory D x)
    (hm : le one m ∈ theory D x)
    (hcop : (gcd r (kernelDegree P.enlarged.E (identityMat P.enlarged.d) P.enlarged.d T m) ≐ one)
      ∈ theory D x) :
    let O := identityMat P.enlarged.d
    let j := kernelAddress P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D T m
      (classIndex P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D O)
    P.enlarged.Active D x j ∧
      (inst2 (characterReader P l F) ((characterValues P l F).label j) (var 0) ≐
        inst2 F (kernelDegree P.enlarged.E O P.enlarged.d T m) (var 0)) ∈ theory D x := by
  intro O j
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D x :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  have o : fullIdeal P.enlarged.E O P.enlarged.d ∈ theory D x :=
    ipra_fact [ordE] => order_ideal ordE
  have hK := ipra_fact [ordE, o, it, hm] => kernel_full ordE o it hm
  have hK_act : P.enlarged.Active D x
      (classIndex P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D
        (idealKernel P.enlarged.E O P.enlarged.d T m)) :=
    ipra_fact [ordE, hK] => (class_list ordE hK).andE₂.andE₁
  have hj_eq := ipra_fact [ordE, o, it, hm] => kernel_on_class ordE o it hm
  have ha : P.enlarged.Active D x j := by
    ipra_derive [hK_act, hj_eq]
    ipra_rw [← hj_eq] at hK_act using [subst_classBit]
    exact hK_act
  have rd := OrderProgram.image_read (p := P.enlarged) ordE (characterResidueTag P l F) ha
  have res := hom.toNormTag.kernel pres ordE hr it hm hcop
  exact ⟨ha, ipra_fact [rd, res] => rd.eqTrans res⟩

-- ============================================================================
-- Section 2: Primitive-recursive class iteration `classPow` and exact orders
-- ============================================================================

private def classPowBase : PTm 1 :=
  let E := fstT (var 0)
  let e := fstT (sndT (var 0))
  let d := fstT (sndT (sndT (var 0)))
  let D := fstT (sndT (sndT (sndT (var 0))))
  classIndex E e d D (identityMat d)

private def classPowStep : PTm 3 :=
  let p := var 2
  let E := fstT p
  let e := fstT (sndT p)
  let d := fstT (sndT (sndT p))
  let D := fstT (sndT (sndT (sndT p)))
  let k := fstT (sndT (sndT (sndT (sndT p))))
  let a := sndT (sndT (sndT (sndT (sndT p))))
  classTimes E e d D k (var 1) a

/-- Primitive-recursive `m`-th power of class address `a` under `classTimes E e d D k`. -/
def classPow {n : ℕ} (E e d D k a m : PTm n) : PTm n :=
  ap2 (rec2 classPowBase classPowStep) m (pairT E (pairT e (pairT d (pairT D (pairT k a)))))

ipra_subst classPow

theorem classPow_zero {n : ℕ} {Γ : List (Fm PTm n)} (E e d D k a : PTm n) :
    Γ ⊢[PRAAx] classPow E e d D k a zero ≐ classIndex E e d D (identityMat d) := by
  ipra_eval [classPow, classPowBase, subst_classIndex, subst_identityMat]

theorem classPow_succ {n : ℕ} {Γ : List (Fm PTm n)} (E e d D k a m : PTm n) :
    Γ ⊢[PRAAx] classPow E e d D k a (succ m) ≐
      classTimes E e d D k (classPow E e d D k a m) a := by
  ipra_eval [classPow, classPowStep, subst_classTimes, subst_ap2]

private def powLabel (b : ClassImage) (k a : PTm 1) : PTm 2 :=
  let up (t : PTm 1) := inst1 t (var 1)
  inst2 b.encoder (classPow (up b.E) (up b.e) (up b.d) (up b.D) (up k) (up a) (var 0)) (var 1)

private theorem powLabel_at (b : ClassImage) (k a i : PTm 1) :
    inst2 (powLabel b k a) i (var 0) = b.label (classPow b.E b.e b.d b.D k a i) := by
  change Syn.subst ![i, var 0] (powLabel b k a) = _
  simp only [powLabel, subst_inst2, subst_classPow, subst_inst1, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var, ClassImage.encoder_at]

/-- For every unary term `m`, `classPow` stays active and maps under `χ ∘ b.label`
to `rem (m * χ(b.label a)) R`. -/
theorem OnClasses.classPow_live_and_read (hom : OnClasses D x b k χ R)
    (ord : orderData b.E b.e b.d b.D ∈ theory D x)
    (pres : ClassPresentations D x b.E b.e b.d b.D k)
    (hR : le one R ∈ theory D x)
    (ha : b.Live D x a) (i : PTm 1) :
    b.Live D x (classPow b.E b.e b.d b.D k a i) ∧
      (inst2 χ (b.label (classPow b.E b.e b.d b.D k a i)) (var 0) ≐
        rem (i * inst2 χ (b.label a) (var 0)) R) ∈ theory D x := by
  let pTerm : PTm 2 :=
    classPow (Syn.shift b.E) (Syn.shift b.e) (Syn.shift b.d) (Syn.shift b.D)
      (Syn.shift k) (Syn.shift a) (var 0)
  let φ : Fm PTm 2 :=
    (classBit (Syn.shift b.E) (Syn.shift b.e) (Syn.shift b.d) (Syn.shift b.D) pTerm ≐ one) ⋏
    (inst2 χ (inst2 (powLabel b k a) (var 0) (var 1)) (var 1) ≐
      rem (var 0 * inst2 χ (Syn.shift (b.label a)) (var 1)) (Syn.shift R))
  have φ_at : ∀ t : PTm 1,
      φ.subst (Syn.inst t) =
        ((classBit b.E b.e b.d b.D (classPow b.E b.e b.d b.D k a t) ≐ one) ⋏
         (inst2 χ (b.label (classPow b.E b.e b.d b.D k a t)) (var 0) ≐
           rem (t * inst2 χ (b.label a) (var 0)) R)) := fun t => by
    simp only [φ, pTerm, Fm.subst_and, Fm.subst_eq, subst_classBit, subst_classPow, subst_inst2,
      rem, subst_ap2, PTm.subst_mul, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero,
      one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    rw [show Syn.inst t 1 = var 0 from rfl, powLabel_at]
  have hbase : φ.subst (Syn.inst zero) ∈ theory D x := by
    rw [φ_at zero]
    refine mem_and_iff.mpr ⟨?_, ?_⟩
    · have hp0 : (classPow b.E b.e b.d b.D k a zero ≐ b.principal) ∈ theory D x :=
        of_derivation .nil (classPow_zero b.E b.e b.d b.D k a)
      have hlive := ClassImage.principal_live (b := b) ord
      ipra_derive [hp0, hlive]
      ipra_rw [← hp0] at hlive using [subst_classBit]
      exact hlive
    · have hp0 : (classPow b.E b.e b.d b.D k a zero ≐ b.principal) ∈ theory D x :=
        of_derivation .nil (classPow_zero b.E b.e b.d b.D k a)
      have hl0 : (b.label b.principal ≐ zero) ∈ theory D x :=
        ipra_fact [ord] => ClassImage.label_principal (b := b) ord
      have hz := hom.zeroχ
      ipra_derive [hp0, hl := b.label_congr hp0, hl0, hz]
      exact (congrInst2 χ (hl.eqTrans hl0) (.eqRefl _)).eqTrans
        (hz.eqTrans ((rem_zero R).eqSymm.eqTrans
          (rem_of_eq (zero_mul (inst2 χ (b.label a) (var 0))).eqSymm)))
  have hstep : ∀ t : PTm 1, φ.subst (Syn.inst t) ∈ theory D x →
      φ.subst (Syn.inst (succ t)) ∈ theory D x := by
    intro t ht
    rw [φ_at t] at ht
    rw [φ_at (succ t)]
    obtain ⟨hlt, hrt⟩ := mem_and_iff.mp ht
    have hs : (classPow b.E b.e b.d b.D k a (succ t) ≐
        b.times k (classPow b.E b.e b.d b.D k a t) a) ∈ theory D x :=
      of_derivation .nil (classPow_succ b.E b.e b.d b.D k a t)
    have hprod_live : b.Live D x (b.times k (classPow b.E b.e b.d b.D k a t) a) :=
      pres.active ord hlt ha
    have hmul := hom.product hlt ha
    refine mem_and_iff.mpr ⟨?_, ?_⟩
    · ipra_derive [hs, hprod_live]
      ipra_rw [← hs] at hprod_live using [subst_classBit]
      exact hprod_live
    · ipra_derive [hs, hl := b.label_congr hs, hmul, hrt, hR]
      let c₀ := inst2 χ (b.label a) (var 0)
      have hposR := Common.pos_of_one_le hR
      have hrem_add := Division.rem_add_congr_all (x := rem (t * c₀) R) (x' := t * c₀)
        (y := c₀) (y' := c₀) (Division.rem_idempotent hposR) (.eqRefl (rem c₀ R))
      exact (congrInst2 χ hl (.eqRefl _)).eqTrans
        (hmul.eqTrans
          ((rem_of_eq (congrAdd hrt (.eqRefl c₀))).eqTrans
            (hrem_add.eqTrans
              (rem_of_eq (((congrAdd (.eqRefl (t * c₀)) (one_mul c₀).eqSymm).eqTrans
                (add_mul t one c₀).eqSymm).eqTrans
                (congrMul (succ_eq_add_one t).eqSymm (.eqRefl c₀)))))))
  have hres := term_induction D x φ ⟨trivial, trivial⟩ hbase hstep i
  rw [φ_at i] at hres
  exact mem_and_iff.mp hres

/-- For any `OnClasses` character of modulus `R ≥ 1` and any active class `a`,
the additive order of `χ(b.label a)` modulo `R` divides into the cardinality lower bound
`addOrder R (χ(b.label a)) ≤ b.card`. -/
theorem OnClasses.addOrder_le_card (hom : OnClasses D x b k χ R)
    (ord : orderData b.E b.e b.d b.D ∈ theory D x)
    (pres : ClassPresentations D x b.E b.e b.d b.D k)
    (hR : le one R ∈ theory D x)
    (ha : b.Live D x a) :
    le (addOrder R (inst2 χ (b.label a) (var 0))) b.card ∈ theory D x := by
  refine injection_le (powLabel b k a) (var 0) ?_ ?_
  · intro i _
    rw [powLabel_at]
    have hl := (hom.classPow_live_and_read ord pres hR ha i).1
    exact ipra_fact [ord, hl] => ClassImage.label_lt ord hl
  · intro i j hi hj heq
    rw [powLabel_at, powLabel_at] at heq
    have ri := (hom.classPow_live_and_read ord pres hR ha i).2
    have rj := (hom.classPow_live_and_read ord pres hR ha j).2
    ipra_derive [hR, hi, hj, heq, ri, rj]
    exact addOrder_mul_rem_inj hR hi hj
      (ri.eqSymm.eqTrans ((congrInst2 χ heq (.eqRefl (var 0))).eqTrans rj))

/-- Transport `TraceOrder.representedQuotient` across an equality of the quotient order. -/
theorem TraceOrder.representedQuotient_congr_order {R₁ R₂ : PTm 1}
    (hrep : A.representedQuotient c R₁ D x) (hR : (R₁ ≐ R₂) ∈ theory D x) :
    A.representedQuotient c R₂ D x := by
  obtain ⟨f, g, y, T, labels, bound, law, cover⟩ := hrep
  refine ⟨f, g, y, T, labels, ?_, ?_, ?_⟩
  · ipra_derive [bound, hR]
    ipra_rw [hR] at bound using [Foundations.BoundedInverse.subst_boundedInto]
    exact bound
  · ipra_derive [law, hR]
    ipra_rw [hR] at law using [subst_completion]
    exact law
  · intro i hi
    exact cover i (ipra_fact [hi, hR] => lt_congr (.eqRefl i) hR.eqSymm hi)

/-- Lower bound `addOrder R (χ(b.label a)) ≤ (characterValues P l F).card` for any
active class `a` of `P.enlarged`. -/
theorem CyclicNormCharacter.addOrder_le_card
    (hom : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (pres : ClassPresentations D x P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D x)
    (ha : P.enlarged.Active D x a) :
    le (addOrder R (inst2 (characterReader P l F) ((characterValues P l F).label a) (var 0)))
      (characterValues P l F).card ∈ theory D x := by
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D x :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  exact (hom.onEnlargedValues ord pres hr).addOrder_le_card ordE pres hom.posR ha

/-- Exact cardinality `(characterValues P l F).card ≐ R` whenever some active class
attains a value coprime to `R`. -/
theorem CyclicNormCharacter.card_eq_of_coprime_active
    (hom : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (pres : ClassPresentations D x P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D x)
    (ha : P.enlarged.Active D x a)
    (hcop : (gcd R (inst2 (characterReader P l F) ((characterValues P l F).label a) (var 0)) ≐ one)
      ∈ theory D x) :
    ((characterValues P l F).card ≐ R) ∈ theory D x := by
  have hle := hom.card_le ord pres hr
  have hge := hom.addOrder_le_card ord pres hr ha
  ipra_derive [hle, hge, hcop]
  exact le_antisymm hle (le_congr (addOrder_of_coprime hcop) (.eqRefl _) hge)

/-- Exact cardinality `(characterValues P l F).card ≐ R` from any coprime full ideal `I`
whose character value `F(weight I P.enlarged.d)` is coprime to `R`. -/
theorem CyclicNormCharacter.card_eq_of_coprime_fullIdeal
    (hom : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (pres : ClassPresentations D x P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D x)
    (hI : fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D x)
    (hcop_r : (gcd r (weight I P.enlarged.d) ≐ one) ∈ theory D x)
    (hcop_R : (gcd R (inst2 F (weight I P.enlarged.d) (var 0)) ≐ one) ∈ theory D x) :
    ((characterValues P l F).card ≐ R) ∈ theory D x := by
  obtain ⟨ha, hval⟩ := hom.reader_of_fullIdeal ord pres hr hI hcop_r
  have hcop : (gcd R (inst2 (characterReader P l F)
      ((characterValues P l F).label
        (classIndex P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D I)) (var 0)) ≐ one)
      ∈ theory D x :=
    ipra_fact [hval, hcop_R] => (Gcd.congrGcd (.eqRefl R) hval).eqTrans hcop_R
  exact hom.card_eq_of_coprime_active ord pres hr ha hcop

/-- Exact represented quotient `A.representedQuotient c R D x` when some active class
attains a value coprime to `R`. -/
theorem CyclicNormCharacter.representedQuotient_exact
    (h : Supported (theory D x) (fun Γ => IndexData Γ A c))
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A c
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ha : let P := traceToOrderProgram A c
          P.enlarged.Active D x a)
    (hcop : let P := traceToOrderProgram A c
            let l := canonicalCharacterModulus P r
            (gcd R (inst2 (characterReader P l F) ((characterValues P l F).label a) (var 0)) ≐ one)
              ∈ theory D x) :
    A.representedQuotient c R D x := by
  let P := traceToOrderProgram A c
  let l := canonicalCharacterModulus P r
  have ord := traceToOrderProgram_mem_orderData h
  have pres := OrderProgram.enlarged_multiple (p := P) ord hr1
  have hr : dvd r l ∈ theory D x := of_derivation .nil (dvd_of_multiple (.eqRefl _))
  have hcard := hom.card_eq_of_coprime_active ord pres hr ha hcop
  exact TraceOrder.representedQuotient_congr_order (hom.representedQuotient h hr1) hcard

/-- Exact divisibility `R ∣ A.indexOrder c` when some active class attains a value coprime to `R`. -/
theorem CyclicNormCharacter.dvd_indexOrder_exact
    (h : Supported (theory D x) (fun Γ => IndexData Γ A c))
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A c
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ha : let P := traceToOrderProgram A c
          P.enlarged.Active D x a)
    (hcop : let P := traceToOrderProgram A c
            let l := canonicalCharacterModulus P r
            (gcd R (inst2 (characterReader P l F) ((characterValues P l F).label a) (var 0)) ≐ one)
              ∈ theory D x) :
    dvd R (A.indexOrder c) ∈ theory D x := by
  obtain ⟨_, uses, data⟩ := h.obtain_context
  exact data.represented_dvd uses (hom.representedQuotient_exact h hr1 ha hcop)

/-- Exact represented quotient `A.representedQuotient c R D x` from a coprime full ideal `I`
with `gcd(R, F(weight I P.enlarged.d)) = 1`. -/
theorem CyclicNormCharacter.representedQuotient_of_fullIdeal
    (h : Supported (theory D x) (fun Γ => IndexData Γ A c))
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A c
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (hI : let P := traceToOrderProgram A c
          fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D x)
    (hcop_r : let P := traceToOrderProgram A c
              (gcd r (weight I P.enlarged.d) ≐ one) ∈ theory D x)
    (hcop_R : let P := traceToOrderProgram A c
              (gcd R (inst2 F (weight I P.enlarged.d) (var 0)) ≐ one) ∈ theory D x) :
    A.representedQuotient c R D x := by
  let P := traceToOrderProgram A c
  let l := canonicalCharacterModulus P r
  have ord := traceToOrderProgram_mem_orderData h
  have pres := OrderProgram.enlarged_multiple (p := P) ord hr1
  have hr : dvd r l ∈ theory D x := of_derivation .nil (dvd_of_multiple (.eqRefl _))
  have hcard := hom.card_eq_of_coprime_fullIdeal ord pres hr hI hcop_r hcop_R
  exact TraceOrder.representedQuotient_congr_order (hom.representedQuotient h hr1) hcard

/-- Exact divisibility `R ∣ A.indexOrder c` from a coprime full ideal `I`
with `gcd(R, F(weight I P.enlarged.d)) = 1`. -/
theorem CyclicNormCharacter.dvd_indexOrder_of_fullIdeal
    (h : Supported (theory D x) (fun Γ => IndexData Γ A c))
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A c
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (hI : let P := traceToOrderProgram A c
          fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D x)
    (hcop_r : let P := traceToOrderProgram A c
              (gcd r (weight I P.enlarged.d) ≐ one) ∈ theory D x)
    (hcop_R : let P := traceToOrderProgram A c
              (gcd R (inst2 F (weight I P.enlarged.d) (var 0)) ≐ one) ∈ theory D x) :
    dvd R (A.indexOrder c) ∈ theory D x := by
  obtain ⟨_, uses, data⟩ := h.obtain_context
  exact data.represented_dvd uses (hom.representedQuotient_of_fullIdeal h hr1 hI hcop_r hcop_R)

/-- Prime-power specialization: `A.representedQuotient c (pw p s) D x` from a coprime full ideal `I`
whose character value is not divisible by `p`. -/
theorem CyclicNormCharacter.primePower_representedQuotient_of_fullIdeal {p s : PTm 1}
    (h : Supported (theory D x) (fun Γ => IndexData Γ A c))
    (hp : prime p ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A c
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p s) F)
    (hI : let P := traceToOrderProgram A c
          fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D x)
    (hcop_r : let P := traceToOrderProgram A c
              (gcd r (weight I P.enlarged.d) ≐ one) ∈ theory D x)
    (hnd : let P := traceToOrderProgram A c
           neg (dvd p (inst2 F (weight I P.enlarged.d) (var 0))) ∈ theory D x) :
    A.representedQuotient c (pw p s) D x :=
  hom.representedQuotient_of_fullIdeal h hr1 hI hcop_r
    (ipra_fact [hp, hnd] => coprime_pow_of_prime_not_dvd hp hnd)

/-- Prime-power specialization: `p^s ∣ A.indexOrder c` from a coprime full ideal `I`
whose character value is not divisible by `p`. -/
theorem CyclicNormCharacter.primePower_dvd_indexOrder_of_fullIdeal {p s : PTm 1}
    (h : Supported (theory D x) (fun Γ => IndexData Γ A c))
    (hp : prime p ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A c
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p s) F)
    (hI : let P := traceToOrderProgram A c
          fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D x)
    (hcop_r : let P := traceToOrderProgram A c
              (gcd r (weight I P.enlarged.d) ≐ one) ∈ theory D x)
    (hnd : let P := traceToOrderProgram A c
           neg (dvd p (inst2 F (weight I P.enlarged.d) (var 0))) ∈ theory D x) :
    dvd (pw p s) (A.indexOrder c) ∈ theory D x := by
  obtain ⟨_, uses, data⟩ := h.obtain_context
  exact data.represented_dvd uses (hom.primePower_representedQuotient_of_fullIdeal h hp hr1 hI hcop_r hnd)

/-- Prime-power valuation lower bound `s ≤ val p (A.indexOrder c)` from a coprime full ideal `I`
whose character value is not divisible by `p`. -/
theorem CyclicNormCharacter.primePower_le_val_indexOrder_of_fullIdeal {p s : PTm 1}
    (h : Supported (theory D x) (fun Γ => IndexData Γ A c))
    (hp : prime p ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A c
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p s) F)
    (hI : let P := traceToOrderProgram A c
          fullIdeal P.enlarged.E I P.enlarged.d ∈ theory D x)
    (hcop_r : let P := traceToOrderProgram A c
              (gcd r (weight I P.enlarged.d) ≐ one) ∈ theory D x)
    (hnd : let P := traceToOrderProgram A c
           neg (dvd p (inst2 F (weight I P.enlarged.d) (var 0))) ∈ theory D x) :
    le s (val p (A.indexOrder c)) ∈ theory D x := by
  have hdvd := hom.primePower_dvd_indexOrder_of_fullIdeal h hp hr1 hI hcop_r hnd
  obtain ⟨_, uses, data⟩ := h.obtain_context
  have hpos : le one (A.indexOrder c) ∈ theory D x := of_derivation uses data.bounds.andE₁
  ipra_derive [hp, hpos, hdvd]
  exact exponent_le_of_dvd hp.andE₁ (Common.pos_of_one_le hpos) hdvd

-- ============================================================================
-- Section 3: Single-large-prime (`k = 1`, `termBinaryBound N e < p`) forcing
-- ============================================================================

private theorem subst_twistAgreement_m {n : ℕ} {Γ : List (Fm PTm n)} (c y : ZB)
    (N e w z : PTm n) {m₁ m₂ : PTm n} (hm : Γ ⊢[PRAAx] m₁ ≐ m₂)
    (ha : Γ ⊢[PRAAx] twistAgreement c y N m₁ e w z) :
    Γ ⊢[PRAAx] twistAgreement c y N m₂ e w z := by
  let φ : Fm PTm (n + 1) :=
    twistAgreement c y (Syn.shift N) (var 0) (Syn.shift e) (Syn.shift w) (Syn.shift z)
  refine eqSubst1_of_eq φ ?_ ?_ hm ha <;>
    simp only [φ, Voronoi.subst_twistAgreement, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]

private theorem subst_primeZeros_level' {n : ℕ} {Γ : List (Fm PTm n)} (c : ZB)
    (q h mult w : PTm n) {N m₁ m₂ : PTm n} (hm : Γ ⊢[PRAAx] m₁ ≐ m₂)
    (ht : Γ ⊢[PRAAx] primeZeros c q h (N * m₁) m₁ mult w) :
    Γ ⊢[PRAAx] primeZeros c q h (N * m₂) m₂ mult w := by
  let φ : Fm PTm (n + 1) :=
    primeZeros c (Syn.shift q) (Syn.shift h) (Syn.shift N * var 0) (var 0)
      (Syn.shift mult) (Syn.shift w)
  refine eqSubst1_of_eq φ ?_ ?_ hm ht <;>
    simp only [φ, Voronoi.subst_primeZeros, PTm.subst_mul, Syn.subst_inst_shift,
      Syn.subst_var, Syn.inst_zero]

/-- Single-large-prime forcing for `CyclicNormCharacter`: at level `N * pw p one`,
if `termBinaryBound N e < p`, `twistAgreement` and base-level parity force `p ∣ |y(1)|`. -/
theorem CyclicNormCharacter.dvd_y_one_of_twistAgreement_large_prime
    {N e p : PTm 1} (y : ZB) (z : PTm 1)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (family : SplitFamily D x (N * pw p one) A G)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p one) F)
    (agree : let P := traceToOrderProgram A one
             let l := canonicalCharacterModulus P r
             let w_v := parameters A G (N * pw p one) (pw p one)
             twistAgreement (coefficients A (characterValues P l F) (characterReader P l F))
               y N (pw p one) e w_v z ∈ theory D x)
    (hpar : dvd (pw p one) (zabs (y.val (monus N one) z + sign e * y.val one z))
              ∈ theory D x)
    (hgt : lt (termBinaryBound N e) p ∈ theory D x) :
    dvd p (zabs (y.val one z)) ∈ theory D x := by
  let M := N * pw p one
  have hM2 : le two M ∈ theory D x := (cN.mul_power one hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  have hp1 : (pw p one ≐ p) ∈ theory D x := of_derivation .nil (Common.pw_one p)
  ipra_derive [large, he, hp, hq, hh, hlev, agree, hpar, htests, hgt, hp1]
  have hlev' := hlev.eqTrans (congrMul (.eqRefl _) (congrMul (.eqRefl N) hp1))
  have agree' := subst_twistAgreement_m _ y N e _ z hp1 agree
  have hpar' := dvd_congr_left hp1 hpar
  have htests' := subst_primeZeros_level' _ _ _ (multiplier N p) _ hp1 htests
  exact Voronoi.dvd_y_one_of_twistAgreement_large_prime _ y _ z
    large he hp hq hh hlev' agree' hpar' htests' hgt

private theorem oddPrime_dvd_level_one {N p : PTm 1}
    (hp : prime p ∈ theory D x) (hne : neg (p ≐ two) ∈ theory D x)
    (hpN : dvd p N ∈ theory D x) :
    dvd (primePowerModulus p one) (N * pw p one) ∈ theory D x := by
  ipra_derive [hp, hne, hpN]
  have hmod := primePowerModulus_eq_pow_odd (s := one) hne
  have hfac := eq_of_dvd' (Euler.N_pos hp.andE₁) hpN
  have hpos := Common.pos_of_one_le (primePowerModulus_one_le (s := one) hp)
  refine dvd_of_eq' hpos (w := quo N p) ?_
  exact (congrMul hfac (.eqRefl _)).eqTrans
    ((by ipra_ring : _ ⊢[PRAAx] p * quo N p * pw p one ≐ (p * pw p one) * quo N p).eqTrans
      (congrMul ((mul_comm p _).eqTrans ((pw_succ p one).eqSymm.eqTrans hmod.eqSymm)) (.eqRefl _)))

/-- Auxiliary-prime-free single-large-prime forcing for any odd prime `p ∣ N`
with `termBinaryBound N e < p` on `SplitFamily D x (N * pw p one) A G`. -/
theorem SplitFamily.oddPrime_dvd_y_one_of_gt_binaryBound
    {N e p : PTm 1} (y : ZB) (z : PTm 1)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x) (hne : neg (p ≐ two) ∈ theory D x)
    (hpN : dvd p N ∈ theory D x)
    (family : SplitFamily D x (N * pw p one) A G)
    (agree : let M := N * pw p one
             let P := traceToOrderProgram A one
             let r := primePowerModulus p one
             let l := canonicalCharacterModulus P r
             let F := primePowerCharTag p one
             let w_v := parameters A G M (pw p one)
             twistAgreement (coefficients A (characterValues P l F) (characterReader P l F))
               y N (pw p one) e w_v z ∈ theory D x)
    (hpar : dvd (pw p one) (zabs (y.val (monus N one) z + sign e * y.val one z))
              ∈ theory D x)
    (hgt : lt (termBinaryBound N e) p ∈ theory D x) :
    dvd p (zabs (y.val one z)) ∈ theory D x := by
  have hM2 : le two (N * pw p one) ∈ theory D x := (cN.mul_power one hp).two_le
  have hr1 : le one (primePowerModulus p one) ∈ theory D x :=
    ipra_fact [hp] => primePowerModulus_one_le hp
  have hom := SplitFamily.primePowerCharTag_cyclicNormCharacter family hM2 hp
    (oddPrime_dvd_level_one hp hne hpN)
  exact hom.dvd_y_one_of_twistAgreement_large_prime y z cN large he hp family hr1 agree hpar hgt

#print axioms CyclicNormCharacter.residue_of_fullIdeal
#print axioms CyclicNormCharacter.reader_of_fullIdeal
#print axioms CyclicNormCharacter.reader_of_kernel
#print axioms subst_classPow
#print axioms classPow_zero
#print axioms classPow_succ
#print axioms OnClasses.classPow_live_and_read
#print axioms OnClasses.addOrder_le_card
#print axioms TraceOrder.representedQuotient_congr_order
#print axioms CyclicNormCharacter.addOrder_le_card
#print axioms CyclicNormCharacter.card_eq_of_coprime_active
#print axioms CyclicNormCharacter.card_eq_of_coprime_fullIdeal
#print axioms CyclicNormCharacter.representedQuotient_exact
#print axioms CyclicNormCharacter.dvd_indexOrder_exact
#print axioms CyclicNormCharacter.representedQuotient_of_fullIdeal
#print axioms CyclicNormCharacter.dvd_indexOrder_of_fullIdeal
#print axioms CyclicNormCharacter.primePower_representedQuotient_of_fullIdeal
#print axioms CyclicNormCharacter.primePower_dvd_indexOrder_of_fullIdeal
#print axioms CyclicNormCharacter.primePower_le_val_indexOrder_of_fullIdeal
#print axioms CyclicNormCharacter.dvd_y_one_of_twistAgreement_large_prime
#print axioms SplitFamily.oddPrime_dvd_y_one_of_gt_binaryBound

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
