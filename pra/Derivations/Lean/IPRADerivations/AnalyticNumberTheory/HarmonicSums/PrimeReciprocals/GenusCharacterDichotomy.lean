import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ImaginaryGenusCyclicIndex
import IPRADerivations.Foundations.GeneratedModels.BoundedSurjections

/-! # General `ClassImage` quotient locking and genus-character dichotomy for `d = 4c + 1`

1. **General `ClassImage` projection & locking**:
   `classImageProject c₂ c₁ := pullTag c₁.encoder c₂.decoder` projects the image of `c₂` onto `c₁`
   whenever `c₂.label a = c₂.label b → c₁.label a = c₁.label b` on live classes, yielding:
   - `classImage_card_le_of_finer`: `c₁.card ≤ c₂.card`.
   - `classImage_card_eq_of_equiv`: mutual label equivalence forces `c₁.card = c₂.card`.
   - `classImage_label_eq_iff_of_finer_of_card_le`: `c₁.card = c₂.card` locks the two equivalence
     relations into agreement on every live class (via `firstInFiber` + `bounded_preimage_spec`).
2. **Presentation-modulus invariance**:
   - `classPresentations_times_eq`: `classTimes` is independent of the `ClassPresentations` modulus
     via `ClassPresentations.product` and `IdealProduct.class_eq`.
   - `orbitQuotient_eq_iff_of_presentations` and `orbitQuotient_card_eq_of_presentations`:
     `orbitQuotient` equality and cardinality are invariant under changing the target modulus.
3. **Genus-character dichotomy & `EulerProjection` for `ℤ[i] ⊗ ℤ[√(-d)] / ℤ[√(-d)]` (`prime d`, `d = 4c + 1`)**:
   Combines `imaginaryGenus_maximalCyclicQuotient_card_eq`,
   `imaginaryGenus_residueOrbit_selectedProjection`, and `imaginaryGenus_residueOrbit_card_le`
   to prove exact cardinality `two` for both `orbitQuotient` and `tagImage`, orbit-locking of
   `modFourTag`, principal-coset value `one`, the `1`/`3` dichotomy on active classes,
   placement of every mod-4 residue `3` active class in the unique non-principal norm coset `one`,
   `ProductCongruence`, and `EulerProjection` via `SelectedProjection.euler`.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis.RationalBlockTriangular (matNeg)
open LeanProofs.IPRA.Analysis.RationalCosetCode (weight_id)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (projection)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat matEq matEq_refl)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.Foundations.BoundedInverse (bounded_preimage_spec)
open LeanProofs.IPRA.Foundations.DivisionBounds (rem_lt)
open LeanProofs.IPRA.Foundations.GeneratedModels
  (boundedInjective_iff boundedInto_iff firstInFiber firstInFiber_spec mem_neg_iff mem_or_iff
   of_derivation surjection_le theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: General `ClassImage` projection, cardinality comparison & locking
-- ============================================================================

section ClassImageLocking

/-- Maps a label `j < c₂.card` of `c₂` to the label of `c₂.decode j` in `c₁`. -/
def classImageProject (c₂ c₁ : ClassImage) : PTm 2 :=
  pullTag c₁.encoder c₂.decoder

theorem classImageProject_at (c₂ c₁ : ClassImage) (j : PTm 1) :
    inst2 (classImageProject c₂ c₁) j (var 0) = c₁.label (c₂.decode j) := by
  unfold classImageProject
  rw [pullTag_at, ClassImage.decoder_at, ClassImage.encoder_at]

private theorem classImageProject_surj {M : PRAModel} {x : M.V}
    {E e d D : PTm 1} {F₁ G₁ F₂ G₂ : PTm 2}
    (ord : orderData E e d D ∈ theory M x)
    (hfiner : ∀ {a b : PTm 1},
      let c₁ : ClassImage := ⟨E, e, d, D, F₁, G₁⟩
      let c₂ : ClassImage := ⟨E, e, d, D, F₂, G₂⟩
      c₁.Live M x a → c₁.Live M x b →
      (c₂.label a ≐ c₂.label b) ∈ theory M x →
      (c₁.label a ≐ c₁.label b) ∈ theory M x)
    {i : PTm 1} (hi : lt i (⟨E, e, d, D, F₁, G₁⟩ : ClassImage).card ∈ theory M x) :
    let c₁ : ClassImage := ⟨E, e, d, D, F₁, G₁⟩
    let c₂ : ClassImage := ⟨E, e, d, D, F₂, G₂⟩
    ∃ j, lt j c₂.card ∈ theory M x ∧
      (inst2 (classImageProject c₂ c₁) j (var 0) ≐ i) ∈ theory M x := by
  intro c₁ c₂
  obtain ⟨ha, hlab_a⟩ := ClassImage.at_index (d := c₁) ord hi
  let j := c₂.label (c₁.decode i)
  have hj : lt j c₂.card ∈ theory M x := ClassImage.in_range (d := c₂) ord ha
  obtain ⟨hb, hlab_b⟩ := ClassImage.at_index (d := c₂) ord hj
  have hsame := hfiner hb ha hlab_b
  refine ⟨j, hj, ?_⟩
  rw [classImageProject_at]
  exact ipra_fact [hsame, hlab_a] => hsame.eqTrans hlab_a

/-- If `c₂` refines `c₁` on live classes of the same order `(E, e, d, D)`, then `c₁.card ≤ c₂.card`. -/
theorem classImage_card_le_of_finer {M : PRAModel} {x : M.V}
    {E e d D : PTm 1} {F₁ G₁ F₂ G₂ : PTm 2}
    (ord : orderData E e d D ∈ theory M x)
    (hfiner : ∀ {a b : PTm 1},
      let c₁ : ClassImage := ⟨E, e, d, D, F₁, G₁⟩
      let c₂ : ClassImage := ⟨E, e, d, D, F₂, G₂⟩
      c₁.Live M x a → c₁.Live M x b →
      (c₂.label a ≐ c₂.label b) ∈ theory M x →
      (c₁.label a ≐ c₁.label b) ∈ theory M x) :
    le (⟨E, e, d, D, F₁, G₁⟩ : ClassImage).card
       (⟨E, e, d, D, F₂, G₂⟩ : ClassImage).card ∈ theory M x :=
  surjection_le (classImageProject ⟨E, e, d, D, F₂, G₂⟩ ⟨E, e, d, D, F₁, G₁⟩)
    (fun _ hi => classImageProject_surj ord hfiner hi)

/-- Mutual label equivalence on live classes of the same order forces equal image cardinalities. -/
theorem classImage_card_eq_of_equiv {M : PRAModel} {x : M.V}
    {E e d D : PTm 1} {F₁ G₁ F₂ G₂ : PTm 2}
    (ord : orderData E e d D ∈ theory M x)
    (hequiv : ∀ {a b : PTm 1},
      let c₁ : ClassImage := ⟨E, e, d, D, F₁, G₁⟩
      let c₂ : ClassImage := ⟨E, e, d, D, F₂, G₂⟩
      c₁.Live M x a → c₁.Live M x b →
      ((c₁.label a ≐ c₁.label b) ∈ theory M x ↔ (c₂.label a ≐ c₂.label b) ∈ theory M x)) :
    ((⟨E, e, d, D, F₁, G₁⟩ : ClassImage).card ≐
     (⟨E, e, d, D, F₂, G₂⟩ : ClassImage).card) ∈ theory M x := by
  have h12 : le (⟨E, e, d, D, F₁, G₁⟩ : ClassImage).card (⟨E, e, d, D, F₂, G₂⟩ : ClassImage).card ∈ theory M x :=
    classImage_card_le_of_finer (F₁ := F₁) (G₁ := G₁) (F₂ := F₂) (G₂ := G₂) ord
      (fun ha hb h => (hequiv ha hb).mpr h)
  have h21 : le (⟨E, e, d, D, F₂, G₂⟩ : ClassImage).card (⟨E, e, d, D, F₁, G₁⟩ : ClassImage).card ∈ theory M x :=
    classImage_card_le_of_finer (F₁ := F₂) (G₁ := G₂) (F₂ := F₁) (G₂ := G₁) ord
      (fun ha hb h => (hequiv ha hb).mp h)
  exact ipra_fact [h12, h21] => le_antisymm h12 h21

/-- If `c₂` refines `c₁` and `c₂.card ≤ c₁.card`, then `c₁.card = c₂.card` and the two label
equivalence relations agree identically on every live class. -/
theorem classImage_label_eq_iff_of_finer_of_card_le {M : PRAModel} {x : M.V}
    {E e d D : PTm 1} {F₁ G₁ F₂ G₂ : PTm 2}
    (ord : orderData E e d D ∈ theory M x)
    (hfiner : ∀ {a b : PTm 1},
      let c₁ : ClassImage := ⟨E, e, d, D, F₁, G₁⟩
      let c₂ : ClassImage := ⟨E, e, d, D, F₂, G₂⟩
      c₁.Live M x a → c₁.Live M x b →
      (c₂.label a ≐ c₂.label b) ∈ theory M x →
      (c₁.label a ≐ c₁.label b) ∈ theory M x)
    (hle : le (⟨E, e, d, D, F₂, G₂⟩ : ClassImage).card
              (⟨E, e, d, D, F₁, G₁⟩ : ClassImage).card ∈ theory M x) :
    let c₁ : ClassImage := ⟨E, e, d, D, F₁, G₁⟩
    let c₂ : ClassImage := ⟨E, e, d, D, F₂, G₂⟩
    (c₁.card ≐ c₂.card) ∈ theory M x ∧
    (∀ {a b : PTm 1}, c₁.Live M x a → c₁.Live M x b →
      ((c₂.label a ≐ c₂.label b) ∈ theory M x ↔ (c₁.label a ≐ c₁.label b) ∈ theory M x)) := by
  intro c₁ c₂
  have h12 : le c₁.card c₂.card ∈ theory M x := classImage_card_le_of_finer ord hfiner
  have hcard : (c₁.card ≐ c₂.card) ∈ theory M x :=
    ipra_fact [h12, hle] => le_antisymm h12 hle
  let π : PTm 2 := classImageProject c₂ c₁
  let σ : PTm 2 := firstInFiber π c₂.card
  have hsec : ∀ {i : PTm 1}, lt i c₂.card ∈ theory M x →
      lt (inst2 σ i (var 0)) c₂.card ∈ theory M x ∧
      (inst2 π (inst2 σ i (var 0)) (var 0) ≐ i) ∈ theory M x := by
    intro i hi
    have hi1 : lt i c₁.card ∈ theory M x :=
      ipra_fact [hi, hcard] => lt_congr (.eqRefl i) hcard.eqSymm hi
    obtain ⟨j, hj, hπj⟩ := classImageProject_surj ord hfiner hi1
    exact firstInFiber_spec π hj hπj
  have hrange := boundedInto_iff.mpr (fun _ hi => (hsec hi).1)
  have hinj := boundedInjective_iff.mpr fun i j hi hj heq => by
    have h1 := (hsec hi).2
    have h2 := (hsec hj).2
    exact ipra_fact [h1, h2, heq] => h1.eqSymm.eqTrans ((congrInst2 π heq (.eqRefl (var 0))).eqTrans h2)
  have hπ_inj : ∀ {j₁ j₂ : PTm 1}, lt j₁ c₂.card ∈ theory M x → lt j₂ c₂.card ∈ theory M x →
      (inst2 π j₁ (var 0) ≐ inst2 π j₂ (var 0)) ∈ theory M x → (j₁ ≐ j₂) ∈ theory M x := by
    intro j₁ j₂ hj₁ hj₂ hπeq
    have hp1 := ipra_fact [hrange, hinj, hj₁] =>
      bounded_preimage_spec σ c₂.card (var 0) j₁ hrange hinj hj₁
    have hp2 := ipra_fact [hrange, hinj, hj₂] =>
      bounded_preimage_spec σ c₂.card (var 0) j₂ hrange hinj hj₂
    have hi₁ : lt (LeanProofs.IPRA.Foundations.BoundedInverse.boundedPreimage σ c₂.card (var 0) j₁) c₂.card ∈ theory M x :=
      ipra_fact [hp1] => hp1.andE₁
    have hs₁ : (inst2 σ _ (var 0) ≐ j₁) ∈ theory M x := ipra_fact [hp1] => hp1.andE₂
    have hi₂ : lt (LeanProofs.IPRA.Foundations.BoundedInverse.boundedPreimage σ c₂.card (var 0) j₂) c₂.card ∈ theory M x :=
      ipra_fact [hp2] => hp2.andE₁
    have hs₂ : (inst2 σ _ (var 0) ≐ j₂) ∈ theory M x := ipra_fact [hp2] => hp2.andE₂
    have hπ1 := (hsec hi₁).2
    have hπ2 := (hsec hi₂).2
    have hieq := ipra_fact [hπ1, hπ2, hs₁, hs₂, hπeq] =>
      hπ1.eqSymm.eqTrans
        ((congrInst2 π hs₁ (.eqRefl (var 0))).eqTrans
          (hπeq.eqTrans ((congrInst2 π hs₂.eqSymm (.eqRefl (var 0))).eqTrans hπ2)))
    exact ipra_fact [hs₁, hs₂, hieq] =>
      hs₁.eqSymm.eqTrans ((congrInst2 σ hieq (.eqRefl (var 0))).eqTrans hs₂)
  refine ⟨hcard, ?_⟩
  intro a b ha hb
  constructor
  · exact hfiner ha hb
  · intro hc1
    let ja := c₂.label a
    let jb := c₂.label b
    have hja : lt ja c₂.card ∈ theory M x := ClassImage.in_range (d := c₂) ord ha
    have hjb : lt jb c₂.card ∈ theory M x := ClassImage.in_range (d := c₂) ord hb
    obtain ⟨hda, hlda⟩ := ClassImage.at_index (d := c₂) ord hja
    obtain ⟨hdb, hldb⟩ := ClassImage.at_index (d := c₂) ord hjb
    have ha' := hfiner hda ha hlda
    have hb' := hfiner hdb hb hldb
    have hπeq : (inst2 π ja (var 0) ≐ inst2 π jb (var 0)) ∈ theory M x := by
      rw [classImageProject_at, classImageProject_at]
      exact ipra_fact [ha', hb', hc1] => (ha'.eqTrans hc1).eqTrans hb'.eqSymm
    exact hπ_inj hja hjb hπeq

end ClassImageLocking

-- ============================================================================
-- Section 2: Presentation-modulus invariance of `classTimes` and `orbitQuotient`
-- ============================================================================

section PresentationModulusInvariance

/-- `OrderProgram.times` does not depend on the choice of `ClassPresentations` modulus. -/
theorem classPresentations_times_eq {M : PRAModel} {x : M.V} {u : OrderProgram} {r₁ r₂ i j : PTm 1}
    (ord : orderData u.E u.e u.d u.D ∈ theory M x)
    (h₁ : ClassPresentations M x u.E u.e u.d u.D r₁)
    (h₂ : ClassPresentations M x u.E u.e u.d u.D r₂)
    (hi : u.Active M x i) (hj : u.Active M x j) :
    (u.times r₁ i j ≐ u.times r₂ i j) ∈ theory M x :=
  (h₁.product ord hi hj).class_eq ord (h₂.product ord hi hj)

/-- Two `ClassHom`s for the same homomorphism `G` at different target presentation moduli
`r₁, r₂` induce identical `orbitQuotient` label equivalence relations on active classes. -/
theorem orbitQuotient_eq_iff_of_presentations {M : PRAModel} {x : M.V}
    {v u : OrderProgram} {k r₁ r₂ a b : PTm 1} {G : PTm 2}
    (f₁ : ClassHom M x v u k r₁ G)
    (f₂ : ClassHom M x v u k r₂ G)
    (ha : u.Active M x a) (hb : u.Active M x b) :
    ((orbitQuotient v u G r₁).label a ≐ (orbitQuotient v u G r₁).label b) ∈ theory M x ↔
      ((orbitQuotient v u G r₂).label a ≐ (orbitQuotient v u G r₂).label b) ∈ theory M x := by
  have e1 := f₁.quotient_eq_iff ha hb
  have e2 := f₂.quotient_eq_iff ha hb
  dsimp only at e1 e2
  rw [e1, e2]
  constructor
  · rintro ⟨i, hi, heq⟩
    have htm := classPresentations_times_eq f₁.target f₁.cod f₂.cod hb (f₁.active hi)
    exact ⟨i, hi, ipra_fact [heq, htm] => heq.eqTrans htm⟩
  · rintro ⟨i, hi, heq⟩
    have htm := classPresentations_times_eq f₁.target f₁.cod f₂.cod hb (f₁.active hi)
    exact ⟨i, hi, ipra_fact [heq, htm] => heq.eqTrans htm.eqSymm⟩

/-- Two `ClassHom`s for the same homomorphism `G` at different target presentation moduli
`r₁, r₂` give `orbitQuotient` tables of identical cardinality. -/
theorem orbitQuotient_card_eq_of_presentations {M : PRAModel} {x : M.V}
    {v u : OrderProgram} {k r₁ r₂ : PTm 1} {G : PTm 2}
    (f₁ : ClassHom M x v u k r₁ G)
    (f₂ : ClassHom M x v u k r₂ G) :
    ((orbitQuotient v u G r₁).card ≐ (orbitQuotient v u G r₂).card) ∈ theory M x :=
  classImage_card_eq_of_equiv f₁.target (fun ha hb => orbitQuotient_eq_iff_of_presentations f₁ f₂ ha hb)

end PresentationModulusInvariance

-- ============================================================================
-- Section 3: Genus-character dichotomy & `EulerProjection` for `d = 4c + 1`
-- ============================================================================

section ImaginaryGenusDichotomy

private theorem enlarged_d_eq (r : OrderProgram) : r.enlarged.d = r.d := rfl

private theorem enlarged_presentations_denom {M : PRAModel} {x : M.V} {r : OrderProgram}
    (ord : orderData r.E r.e r.d r.D ∈ theory M x) :
    ClassPresentations M x r.enlarged.E r.enlarged.e r.enlarged.d r.enlarged.D
      (classDenominator r.d r.enlarged.D) :=
  (congrArg
    (fun d₀ => ClassPresentations M x r.enlarged.E r.enlarged.e r.enlarged.d r.enlarged.D
      (classDenominator d₀ r.enlarged.D)) (enlarged_d_eq r)).mp
    (OrderProgram.enlarged_presentations (p := r) ord)

private theorem enlarged_multiple_denom {M : PRAModel} {x : M.V} {r : OrderProgram} {m : PTm 1}
    (ord : orderData r.E r.e r.d r.D ∈ theory M x) (hm : le one m ∈ theory M x) :
    ClassPresentations M x r.enlarged.E r.enlarged.e r.enlarged.d r.enlarged.D
      (m * classDenominator r.d r.enlarged.D) :=
  (congrArg
    (fun d₀ => ClassPresentations M x r.enlarged.E r.enlarged.e r.enlarged.d r.enlarged.D
      (m * classDenominator d₀ r.enlarged.D)) (enlarged_d_eq r)).mp
    (OrderProgram.enlarged_multiple (p := r) ord hm)

private theorem pureQuadratic_modFour_normTag_enlarged (M : PRAModel) (x : M.V) {c d : PTm 1}
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let q := pureQuadraticOrderProgram d
    NormTag M x q.enlarged.E q.enlarged.d (two * two) modFourTag :=
  (congrArg
    (fun d₀ => NormTag M x (pureQuadraticOrderProgram d).enlarged.E d₀ (two * two) modFourTag)
    (enlarged_d_eq (pureQuadraticOrderProgram d)).symm).mp
    (pureQuadratic_enlarged_modFour_normTag M x disc)

private theorem one_lt_four_gc {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] lt (one : PTm n) (two * two) :=
  le_of_eq_add (d := two) (by ipra_ring)

private theorem orbitQuotient_G_eq {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {U : PTm 2} {k a b : PTm 1} :
    (inst2 (orbitQuotient p q U k).G a (var 0) ≐
     inst2 (orbitQuotient p q U k).G b (var 0)) ∈ theory M x := by
  change (inst2 (zero : PTm 2) a (var 0) ≐ inst2 (zero : PTm 2) b (var 0)) ∈ theory M x
  simp only [inst2, ConciseIPRA.PTm.subst_zero]
  ipra_derive []
  exact .eqRefl (zero : PTm 1)

private theorem pureQuadratic_d_eq_two (d : PTm 1) :
    (pureQuadraticOrderProgram d).d = two := rfl

private theorem pureQuadratic_enlarged_multiple_two {M : PRAModel} {x : M.V} {d m : PTm 1}
    (ord_q : orderData (pureQuadraticOrderProgram d).E (pureQuadraticOrderProgram d).e
      (pureQuadraticOrderProgram d).d (pureQuadraticOrderProgram d).D ∈ theory M x)
    (hm : le one m ∈ theory M x) :
    let q := pureQuadraticOrderProgram d
    ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D
      (m * classDenominator two q.enlarged.D) :=
  (congrArg
    (fun d₀ => ClassPresentations M x (pureQuadraticOrderProgram d).enlarged.E
      (pureQuadraticOrderProgram d).enlarged.e (pureQuadraticOrderProgram d).enlarged.d
      (pureQuadraticOrderProgram d).enlarged.D
      (m * classDenominator d₀ (pureQuadraticOrderProgram d).enlarged.D))
    (pureQuadratic_d_eq_two d)).mp
    (enlarged_multiple_denom (r := pureQuadraticOrderProgram d) ord_q hm)

private theorem not_dvd_two_of_gcd_four_one {Δ : List (Fm PTm 1)} {u : PTm 1}
    (hcop : Δ ⊢[PRAAx] gcd (two * two) u ≐ one)
    (h2u : Δ ⊢[PRAAx] dvd two u) :
    Δ ⊢[PRAAx] Fm.bot := by
  have h24 : Δ ⊢[PRAAx] dvd two (two * two) := dvd_of_multiple (k := two) (.eqRefl _)
  have h2g : Δ ⊢[PRAAx] dvd two (gcd (two * two) u) := gcd_greatest_of_dvd h24 h2u
  have h21 : Δ ⊢[PRAAx] dvd two one := dvd_congr hcop h2g
  have hq : Δ ⊢[PRAAx] one ≐ two * quo one two :=
    (div_mod_eq one two).eqTrans ((congrAdd (.eqRefl _) h21).eqTrans (add_zero _))
  refine .orE (zero_or_succ (quo one two)) ?_ ?_
  · have h0 : ((quo one two ≐ zero) :: Δ) ⊢[PRAAx] one ≐ zero :=
      hq.wk.eqTrans ((congrMul (.eqRefl two) Prf.hyp0).eqTrans (mul_zero two))
    exact succ_ne_zero h0
  · have hle : ((quo one two ≐ succ (pred (quo one two))) :: Δ) ⊢[PRAAx] le two one :=
      le_congr (Common.mul_one_right two) hq.wk.eqSymm
        (Common.mul_le_mul (le_refl two) (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)))
    exact lt_irrefl one _ hle

private theorem rem_four_one_or_three {Δ : List (Fm PTm 1)} {u : PTm 1}
    (hcop : Δ ⊢[PRAAx] gcd (two * two) u ≐ one) :
    Δ ⊢[PRAAx] (rem u (two * two) ≐ one) ⋎ (rem u (two * two) ≐ succ two) := by
  have h4pos : Δ ⊢[PRAAx] two * two ≐ succ (pred (two * two)) :=
    Common.pos_of_one_le pos_four_ig
  have hlt4 : Δ ⊢[PRAAx] lt (rem u (two * two)) (two * two) :=
    rem_lt u (two * two) pos_four_ig
  have hdm : Δ ⊢[PRAAx] u ≐ (two * two) * quo u (two * two) + rem u (two * two) :=
    (div_mod_at (x := u) h4pos).andE₁
  have h24 : Δ ⊢[PRAAx] dvd two (two * two) := dvd_of_multiple (k := two) (.eqRefl _)
  ipra_rcases lt_four_cases_ig hlt4 as h0 | h1 | h2 | h3 with [hcop, hdm, h24]
  · have h2r : _ ⊢[PRAAx] dvd two (rem u (two * two)) :=
      dvd_congr h0.eqSymm (dvd_of_multiple (k := zero) (mul_zero two).eqSymm)
    have h2u : _ ⊢[PRAAx] dvd two u :=
      dvd_congr hdm.eqSymm (dvd_add_all (dvd_mul_all _ h24) h2r)
    exact .botE _ (not_dvd_two_of_gcd_four_one hcop h2u)
  · exact .orI₁ h1
  · have h2r : _ ⊢[PRAAx] dvd two (rem u (two * two)) :=
      dvd_congr h2.eqSymm (dvd_of_multiple (k := one) (Common.mul_one_right two).eqSymm)
    have h2u : _ ⊢[PRAAx] dvd two u :=
      dvd_congr hdm.eqSymm (dvd_add_all (dvd_mul_all _ h24) h2r)
    exact .botE _ (not_dvd_two_of_gcd_four_one hcop h2u)
  · exact .orI₂ h3

private theorem imaginaryGenus_classHom_at {M : PRAModel} {x : M.V} {c d r : PTm 1}
    (hd : prime d ∈ theory M x)
    (_disc : (d ≐ two * two * c + one) ∈ theory M x)
    (pres_q : ClassPresentations M x
      (pureQuadraticOrderProgram d).enlarged.E
      (pureQuadraticOrderProgram d).enlarged.e
      (pureQuadraticOrderProgram d).enlarged.d
      (pureQuadraticOrderProgram d).enlarged.D r) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    ClassHom M x p.enlarged q.enlarged k_p r U := by
  intro p q k_p ν U
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x := ipra_fact [hd] => imaginaryGenus_orderData hd
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have hdim : (p.d ≐ two * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (.eqRefl (two * two))
  have hup : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (imaginaryGenus_unit_eq d)
  have huq : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  have htab := of_derivation (M := M) (x := x) .nil (imaginaryGenus_isQuadraticBlockTable (Γ := []) d)
  have hcyc := quadraticBlock_cyclicInclusion (M := M) (x := x) (p := p) (q := q)
    (B := matNeg (identityMat two) two two) ord_p ord_q hdim hup huq htab
  have pres_p := enlarged_presentations_denom (r := p) ord_p
  exact hcyc.cyclic.relativeNorm.classHom pres_p pres_q

/-- Exact cardinality `((orbitQuotient p.enlarged q.enlarged U k_q).card ≐ two)` at the
mod-4-divisible presentation modulus `k_q = 4 * classDenominator two q.enlarged.D`. -/
theorem imaginaryGenus_orbitQuotient_card_eq {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    ((orbitQuotient p.enlarged q.enlarged U k_q).card ≐ two) ∈ theory M x := by
  intro p q k_p k_q ν U
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have pres_r0 := enlarged_presentations_denom (r := q) ord_q
  have pres_kq := pureQuadratic_enlarged_multiple_two ord_q (of_derivation (M := M) (x := x) .nil pos_four_ig)
  have f0 := imaginaryGenus_classHom_at hd disc pres_r0
  have fq := imaginaryGenus_classHom_at hd disc pres_kq
  have heq := orbitQuotient_card_eq_of_presentations fq f0
  have hmax := imaginaryGenus_maximalCyclicQuotient_card_eq hd disc
  exact ipra_fact [heq, hmax] => heq.eqTrans hmax

private theorem imaginaryGenus_residueOrbit_finer {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (_disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let G := orbitReader p.enlarged q.enlarged U k_q
    ∀ {a b : PTm 1},
      (orbitQuotient p.enlarged q.enlarged U k_q).Live M x a →
      (orbitQuotient p.enlarged q.enlarged U k_q).Live M x b →
      ((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x →
      ((orbitQuotient p.enlarged q.enlarged U k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged U k_q).label b) ∈ theory M x := by
  intro p q k_p k_q ν U F G a b ha hb hlab
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  have hG := ((ClassImage.equal_tags (b := q.enlarged.tagImage F G) ord_qe ha hb).mp hlab).2
  exact (ClassImage.equal_tags (b := orbitQuotient p.enlarged q.enlarged U k_q) ord_qe ha hb).mpr
    ⟨hG, orbitQuotient_G_eq⟩

/-- Exact cardinality `((q.enlarged.tagImage F G).card ≐ two)` for the joint
`modFourTag × orbitReader` image of `(pureQuadraticOrderProgram d).enlarged` (`prime d`, `d = 4c + 1`). -/
theorem imaginaryGenus_residueOrbit_card_eq {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let G := orbitReader p.enlarged q.enlarged U k_q
    ((q.enlarged.tagImage F G).card ≐ two) ∈ theory M x := by
  intro p q k_p k_q ν U F G
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  have hge := classImage_card_le_of_finer ord_qe (imaginaryGenus_residueOrbit_finer hd disc)
  have hq := imaginaryGenus_orbitQuotient_card_eq hd disc
  have hle := imaginaryGenus_residueOrbit_card_le hd disc
  exact ipra_fact [hge, hq, hle] => le_antisymm hle (le_congr hq (.eqRefl _) hge)

/-- Orbit locking: on `(pureQuadraticOrderProgram d).enlarged` (`prime d`, `d = 4c + 1`),
`orbitReader` and `tagImage F G` induce identical equivalence relations, and equal norm-orbit
cosets force equal `modFourTag` values. -/
theorem imaginaryGenus_orbit_locks_modFourTag {M : PRAModel} {x : M.V} {c d a b : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (ha : (pureQuadraticOrderProgram d).enlarged.Active M x a)
    (hb : (pureQuadraticOrderProgram d).enlarged.Active M x b) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let G := orbitReader p.enlarged q.enlarged U k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged U k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged U k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  intro p q k_p k_q ν U F G
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  have hq := imaginaryGenus_orbitQuotient_card_eq hd disc
  have hle := imaginaryGenus_residueOrbit_card_le hd disc
  have hle' : le (q.enlarged.tagImage F G).card (orbitQuotient p.enlarged q.enlarged U k_q).card ∈ theory M x :=
    ipra_fact [hq, hle] => le_congr (.eqRefl _) hq.eqSymm hle
  have hlock := (classImage_label_eq_iff_of_finer_of_card_le ord_qe
    (imaginaryGenus_residueOrbit_finer hd disc) hle').2 ha hb
  refine ⟨hlock, fun hG => ?_⟩
  have hqo : ((orbitQuotient p.enlarged q.enlarged U k_q).label a ≐
      (orbitQuotient p.enlarged q.enlarged U k_q).label b) ∈ theory M x :=
    (ClassImage.equal_tags (b := orbitQuotient p.enlarged q.enlarged U k_q) ord_qe ha hb).mpr
      ⟨hG, orbitQuotient_G_eq⟩
  exact ((ClassImage.equal_tags (b := q.enlarged.tagImage F G) ord_qe ha hb).mp (hlock.mpr hqo)).1

private theorem imaginaryGenus_modFourTag_principal_one {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let q := pureQuadraticOrderProgram d
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    (inst2 F q.enlarged.principal (var 0) ≐ one) ∈ theory M x := by
  intro q k_q F
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  have pres_q := pureQuadratic_enlarged_multiple_two ord_q (of_derivation (M := M) (x := x) .nil pos_four_ig)
  have h4k : dvd (two * two) k_q ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (dvd_of_multiple (k := classDenominator two q.enlarged.D) (.eqRefl _))
  have t := pureQuadratic_modFour_normTag_enlarged M x disc
  have hid_full := ipra_fact [ord_qe] => order_ideal ord_qe
  have hcop1 : (gcd (two * two) (weight (identityMat q.enlarged.d) q.enlarged.d) ≐ one)
      ∈ theory M x := by
    ipra_derive []
    with_reducible ipra_rw [weight_id q.enlarged.d] using [Gcd.congrGcd]
    exact coprime_one (two * two)
  have h1 := t.index pres_q ord_qe h4k hid_full hcop1
  ipra_derive [h1]
  with_reducible ipra_rw [weight_id q.enlarged.d] at h1 using [subst_inst2]
  refine h1.eqTrans ?_
  unfold modFourTag
  simp only [inst2, subst_ap2, Syn.subst_var, Matrix.cons_val_zero,
    PTm.subst_mul, PTm.subst_succ, PTm.subst_zero]
  exact (Division.div_mod_of_lt (Common.pos_of_one_le pos_four_ig) one_lt_four_gc).andE₂

/-- Every active class in the principal norm coset of `p.enlarged → q.enlarged` has `modFourTag = 1`. -/
theorem imaginaryGenus_principalCoset_modFourTag_one {M : PRAModel} {x : M.V} {c d a : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (ha : (pureQuadraticOrderProgram d).enlarged.Active M x a)
    (hcoset : ((orbitQuotient (imaginaryGenusOrderProgram d).enlarged
        (pureQuadraticOrderProgram d).enlarged
        (normReader (imaginaryGenusOrderProgram d).enlarged (pureQuadraticOrderProgram d).enlarged
          (cyclicReader (imaginaryGenusOrderProgram d) (pureQuadraticOrderProgram d)
            (transportMatrix (imaginaryGenusOrderProgram d) (imaginaryGenusOrderProgram d)
              (quadraticBlockInvolution two)) (projection two two) two)
          two (classDenominator (imaginaryGenusOrderProgram d).d (imaginaryGenusOrderProgram d).enlarged.D))
        ((two * two) * classDenominator two (pureQuadraticOrderProgram d).enlarged.D)).label a ≐ zero)
      ∈ theory M x) :
    let q := pureQuadraticOrderProgram d
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    (inst2 F a (var 0) ≐ one) ∈ theory M x := by
  intro q k_q F
  let p := imaginaryGenusOrderProgram d
  let k_p := classDenominator p.d p.enlarged.D
  let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
  let U := normReader p.enlarged q.enlarged ν two k_p
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  have pres_q := pureQuadratic_enlarged_multiple_two ord_q (of_derivation (M := M) (x := x) .nil pos_four_ig)
  have fq := imaginaryGenus_classHom_at hd disc pres_q
  have hp_act : q.enlarged.Active M x q.enlarged.principal :=
    ClassImage.principal_live (b := orbitQuotient p.enlarged q.enlarged U k_q) ord_qe
  have hmem := (fq.quotient_zero_iff ha).mp hcoset
  have hG := (fq.orbit_unit_iff ha).mpr hmem
  have hF_eq := (imaginaryGenus_orbit_locks_modFourTag hd disc ha hp_act).2 hG
  have hF_1 := imaginaryGenus_modFourTag_principal_one hd disc
  exact ipra_fact [hF_eq, hF_1] => hF_eq.eqTrans hF_1

/-- Every active class of `(pureQuadraticOrderProgram d).enlarged` (`prime d`, `d = 4c + 1`)
has `modFourTag` equal to `1` or `3`. -/
theorem imaginaryGenus_modFour_dichotomy {M : PRAModel} {x : M.V} {c d a : PTm 1}
    (hd : prime d ∈ theory M x)
    (_disc : (d ≐ two * two * c + one) ∈ theory M x)
    (ha : (pureQuadraticOrderProgram d).enlarged.Active M x a) :
    let q := pureQuadraticOrderProgram d
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    (inst2 F a (var 0) ≐ one) ∈ theory M x ∨ (inst2 F a (var 0) ≐ succ two) ∈ theory M x := by
  intro q k_q F
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  have pres_q := pureQuadratic_enlarged_multiple_two ord_q (of_derivation (M := M) (x := x) .nil pos_four_ig)
  have h4k : dvd (two * two) k_q ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (dvd_of_multiple (k := classDenominator two q.enlarged.D) (.eqRefl _))
  have hcop := (pres_q.coprime ord_qe ha h4k).1
  have hor := ipra_fact [hcop] => rem_four_one_or_three hcop
  have hval : inst2 F a (var 0) = rem (classCofactor q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q a) (two * two) := by
    rw [classResidueTag_at]
    unfold modFourTag
    simp only [inst2, subst_ap2, Syn.subst_var, Matrix.cons_val_zero, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero]
  rw [hval]
  exact mem_or_iff.mp hor

/-- Every active class with `modFourTag = 3` lies in the unique non-principal norm coset `one`,
and locks `modFourTag` at `decode one` to `3`. -/
theorem imaginaryGenus_modFour_three_nonprincipalCoset {M : PRAModel} {x : M.V} {c d a : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (ha : (pureQuadraticOrderProgram d).enlarged.Active M x a)
    (h3 :
      let q := pureQuadraticOrderProgram d
      let k_q := (two * two) * classDenominator two q.enlarged.D
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
      (inst2 F a (var 0) ≐ succ two) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let Q := orbitQuotient p.enlarged q.enlarged U k_q
    (Q.label a ≐ one) ∈ theory M x ∧
    (inst2 F (Q.decode one) (var 0) ≐ succ two) ∈ theory M x := by
  intro p q k_p k_q ν U F Q
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  have hcard : (Q.card ≐ two) ∈ theory M x := imaginaryGenus_orbitQuotient_card_eq hd disc
  have hlt_lab : lt (Q.label a) two ∈ theory M x :=
    ipra_fact [h := ClassImage.in_range (d := Q) ord_qe ha, hcard] => lt_congr (.eqRefl _) hcard h
  have hlab_one : (Q.label a ≐ one) ∈ theory M x := by
    rcases mem_or_iff.mp (ipra_fact [hlt_lab] => lt_two_cases_ig hlt_lab) with h0 | h1
    · have h1_tag := imaginaryGenus_principalCoset_modFourTag_one hd disc ha h0
      have hne : neg (one ≐ succ two) ∈ theory M x :=
        of_derivation (M := M) (x := x) .nil (Common.ne_of_lt (le_succ_self two))
      exact False.elim ((mem_neg_iff.mp hne) (ipra_fact [h1_tag, h3] => h1_tag.eqSymm.eqTrans h3))
    · exact h1
  have hlt1 : lt one Q.card ∈ theory M x :=
    ipra_fact [hcard] => lt_congr (.eqRefl one) hcard.eqSymm (le_refl two)
  obtain ⟨hd1_live, hd1_lab⟩ := ClassImage.at_index (d := Q) ord_qe hlt1
  have hQeq : (Q.label a ≐ Q.label (Q.decode one)) ∈ theory M x :=
    ipra_fact [hlab_one, hd1_lab] => hlab_one.eqTrans hd1_lab.eqSymm
  have hGeq := ((ClassImage.equal_tags (b := Q) ord_qe ha hd1_live).mp hQeq).1
  have hFeq := (imaginaryGenus_orbit_locks_modFourTag hd disc ha hd1_live).2 hGeq
  exact ⟨hlab_one, ipra_fact [hFeq, h3] => hFeq.eqSymm.eqTrans h3⟩

private theorem opaque_tagImage_productCongruence
    {M : PRAModel} {x : M.V} {v u : OrderProgram} {k_s k_p r : PTm 1} {F₀ U : PTm 2}
    (ord_u : orderData u.E u.e u.d u.D ∈ theory M x)
    (pres_u : ClassPresentations M x u.E u.e u.d u.D k_p)
    (t : NormTag M x u.E u.d r F₀)
    (hr : dvd r k_p ∈ theory M x)
    (hhom : ClassHom M x v u k_s k_p U) :
    (u.tagImage (classResidueTag u.E u.e u.d u.D k_p F₀)
      (orbitReader v u U k_p)).ProductCongruence M x k_p :=
  ClassImage.product_congruence
    (M := M) (x := x)
    (b := u.tagImage (classResidueTag u.E u.e u.d u.D k_p F₀) (orbitReader v u U k_p))
    (k := k_p)
    ord_u pres_u (t.congruence pres_u ord_u hr) hhom.orbit_congruence

/-- `ProductCongruence` for the joint `modFourTag × orbitReader` image on
`(pureQuadraticOrderProgram d).enlarged` (`prime d`, `d = 4c + 1`). -/
theorem imaginaryGenus_residueOrbit_productCongruence {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let G := orbitReader p.enlarged q.enlarged U k_q
    (q.enlarged.tagImage F G).ProductCongruence M x k_q := by
  intro p q k_p k_q ν U F G
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  have pres_q := pureQuadratic_enlarged_multiple_two ord_q (of_derivation (M := M) (x := x) .nil pos_four_ig)
  have h4k : dvd (two * two) k_q ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (dvd_of_multiple (k := classDenominator two q.enlarged.D) (.eqRefl _))
  have fq := imaginaryGenus_classHom_at hd disc pres_q
  exact @opaque_tagImage_productCongruence M x p.enlarged q.enlarged k_p k_q (two * two) modFourTag U
    ord_qe pres_q (pureQuadratic_modFour_normTag_enlarged M x disc) h4k fq

/-- Unconditional `EulerProjection` for `ℤ[√(-d)]` relative to `ℤ[i] ⊗ ℤ[√(-d)]`
(`prime d`, `d = 4c + 1`), obtained via `SelectedProjection.euler`. -/
theorem imaginaryGenus_residueOrbit_eulerProjection {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let G := orbitReader p.enlarged q.enlarged U k_q
    q.EulerProjection p M x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) one two := by
  intro p q k_p k_q ν U F G
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have pres_q := pureQuadratic_enlarged_multiple_two ord_q (of_derivation (M := M) (x := x) .nil pos_four_ig)
  exact @OrderProgram.SelectedProjection.euler M x q p one two k_q F G
    (imaginaryGenus_residueOrbit_selectedProjection hd disc) ord_q pres_q
    (imaginaryGenus_residueOrbit_productCongruence hd disc)

end ImaginaryGenusDichotomy

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
