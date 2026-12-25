import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ImaginaryGenusSplitEulerBounds

/-! # Exact `mod 4 = 1` characterization of `zeroLabelFilter` and two-sided exponent-2 Euler sandwich for `ℤ[√(-d)]` (`d = 4c + 1`)

Combines `ImaginaryGenusTwoWayDichotomy`, `ImaginaryGenusSplitEulerBounds`,
`CyclicContractionSelectedProjection`, and `MaximalOrderEulerLower` outside `GRH/`
with zero `GRH/` direct or transitive imports:

1. **Section 1 (Exact `mod 4 = 1` characterization of `zeroLabelFilter`)**:
   - `selected_zeroLabelFilter_iff_public`: public characterization of `zeroLabelFilter`.
   - `pureQuadratic_degreeOne_shifted_zero_iff_modFour_one`: at every degree-1 prime kernel
     over prime `m > 2` on `(pureQuadraticOrderProgram d).enlarged`, the joint
     `modFourTag × orbitReader` label of `shifted T m principal` is `0` iff `m ≡ 1 (mod 4)`.
   - `pureQuadratic_ordered_zeroLabel_iff_modFour_one`: lifts to ordered degree-1 rows
     of `upperTable` via `productCongruence_partner_zero_iff`.
   - `pureQuadratic_ordered_zeroLabel_rb_one`: for `m > d`, `zeroLabelFilter`-selected
     ordered rows satisfy both `m ≡ 1 (mod 4)` and `rb d m = 1`.

2. **Section 2 (Unconditional exponent-2 `euler_tags` upper bound)**:
   - `imaginaryGenus_zeroLabel_euler_tags_two`: eliminates `hsel` from
     `imaginaryGenus_euler_tags_two` at `W := zeroLabelFilter ...`.

3. **Section 3 (Arbitrary-cutoff `Projects` contraction & two-sided exponent-2 Euler sandwich)**:
   - `cyclicInclusion_projects_at_cutoff`: generalizes
     `CyclicInclusion.selectedProjection_of_contracted_zero` to arbitrary `L`.
   - `imaginaryGenus_projects_at_cutoff`: instantiates on `ℤ[i] ⊗ ℤ[√(-d)] / ℤ[√(-d)]`
     at `B := one`, `n := two`, arbitrary `L`.
   - `imaginaryGenus_zeroLabel_euler_sandwich_two`: combines `OrderProgram.euler_lower`,
     `Projects.lower`, and `imaginaryGenus_zeroLabel_euler_tags_two` into a complete
     two-sided matched-exponent-`two` Euler sandwich on `upperTable` for every `L ≥ 1`. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalCosetCode (weight_id)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (projection)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalLatticePreimage (preimage_mem_iff)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat matEq matEq_refl matMul)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.Foundations.BoundedClasses (subst_index)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.WeightedSelection (denominator weight)

-- ============================================================================
-- Section 1: Exact `mod 4 = 1` characterization of `zeroLabelFilter`
-- ============================================================================

section ZeroLabelCharacterization

private theorem enlarged_d_eq_ps (r : OrderProgram) : r.enlarged.d = r.d := rfl

private theorem pureQuadratic_d_eq_two_ps (d : PTm 1) :
    (pureQuadraticOrderProgram d).d = two := rfl

private theorem pureQuadratic_enlarged_d_eq_two_ps (d : PTm 1) :
    (pureQuadraticOrderProgram d).enlarged.d = two :=
  (enlarged_d_eq_ps (pureQuadraticOrderProgram d)).trans (pureQuadratic_d_eq_two_ps d)

private theorem pureQuadratic_enlarged_multiple_two_ps {M : PRAModel} {x : M.V} {d m : PTm 1}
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
    (pureQuadratic_enlarged_d_eq_two_ps d)).mp
    (OrderProgram.enlarged_multiple (p := pureQuadraticOrderProgram d) ord_q hm)

private theorem pureQuadratic_modFour_normTag_enlarged_ps (M : PRAModel) (x : M.V) {c d : PTm 1}
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let q := pureQuadraticOrderProgram d
    NormTag M x q.enlarged.E q.enlarged.d (two * two) modFourTag :=
  (congrArg
    (fun d₀ => NormTag M x (pureQuadraticOrderProgram d).enlarged.E d₀ (two * two) modFourTag)
    (pureQuadratic_enlarged_d_eq_two_ps d).symm).mp
    (pureQuadratic_enlarged_modFour_normTag M x disc)

private theorem pw_two_two_ps {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] pw two (succ (succ zero)) ≐ two * two :=
  (pw_succ two (succ zero)).eqTrans
    (congrMul ((pw_succ two zero).eqTrans
      ((congrMul (pw_zero two) (.eqRefl two)).eqTrans (one_mul two))) (.eqRefl two))

private theorem inst2_modFourTag_ps (u : PTm 1) :
    inst2 modFourTag u (var 0) = rem u (two * two) := by
  simp only [modFourTag, inst2, rem, subst_ap2, Syn.subst_var, Matrix.cons_val_zero,
    PTm.subst_mul, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem rem_one_four_ps {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] rem (one : PTm n) (two * two) ≐ one :=
  (Division.div_mod_of_lt (Common.pos_of_one_le pos_four_ig)
    (le_of_eq_add (d := two) (by ipra_ring))).andE₂

/-- Public characterization of `zeroLabelFilter` selection on a `ClassImage`. -/
theorem selected_zeroLabelFilter_iff_public
    {M : PRAModel} {x : M.V} (img : ClassImage) (bp : ClassTable) (t : PTm 1) :
    Foundations.WeightedSelection.selected M x (zeroLabelFilter img bp) t (var 0) ↔
      (img.label (bp.step t img.principal) ≐ zero) ∈ theory M x := by
  unfold Foundations.WeightedSelection.selected ClassImage.label ClassImage.seed
    ClassTable.step ClassTable.right ClassTable.modulus
  change (Syn.subst ![t, var 0] (zeroLabelFilter img bp) ≐ zero) ∈ theory M x ↔ _
  simp only [zeroLabelFilter, subst_index, subst_classSeed, subst_kernelAddress, subst_inst1,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]
  rfl

/-- At every degree-1 prime kernel over prime `m > 2` on `(pureQuadraticOrderProgram d).enlarged`
(`prime d`, `d = 4c + 1`), the joint `modFourTag × orbitReader` label of
`shifted T m principal` equals `0` iff `m ≡ 1 (mod 4)`. -/
theorem pureQuadratic_degreeOne_shifted_zero_iff_modFour_one {M : PRAModel} {x : M.V}
    {c d m T : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (hgt2 : lt two m ∈ theory M x)
    (it : RationalIntegralBlocks.integerRect T two one ∈ theory M x)
    (hdeg : (kernelDegree (pureQuadraticOrderProgram d).enlarged.E (identityMat two) two T m ≐ m)
      ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let G := orbitReader p.enlarged q.enlarged U k_q
    let c_img := q.enlarged.tagImage F G
    (c_img.label (c_img.shifted T m c_img.principal) ≐ zero) ∈ theory M x ↔
      (rem m (two * two) ≐ one) ∈ theory M x := by
  intro p q k_p k_q ν U F G c_img
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x :=
    ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  obtain ⟨hj_act, hj_tag⟩ := pureQuadratic_degreeOne_kernel_modFourTag hd disc hm hgt2 it hdeg
  let j := kernelAddress q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D T m
    (classIndex q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D (identityMat q.enlarged.d))
  have hp_act : q.enlarged.Active M x c_img.principal :=
    ClassImage.principal_live (b := c_img) ord_qe
  let Q := orbitQuotient p.enlarged q.enlarged U k_q
  have hc_princ : (c_img.label c_img.principal ≐ zero) ∈ theory M x :=
    ipra_fact [ord_qe] => ClassImage.label_principal (b := c_img) ord_qe
  have hQ_princ : (Q.label c_img.principal ≐ zero) ∈ theory M x :=
    ipra_fact [ord_qe] => ClassImage.label_principal (b := Q) ord_qe
  have hlock := (imaginaryGenus_orbit_locks_modFourTag hd disc hj_act hp_act).1
  have hiff_Q := imaginaryGenus_principalCoset_iff_modFourTag_one hd disc hj_act
  constructor
  · intro h0
    have hlab_c : (c_img.label j ≐ c_img.label c_img.principal) ∈ theory M x :=
      ipra_fact [h0, hc_princ] => h0.eqTrans hc_princ.eqSymm
    have hlab_Q := hlock.mp hlab_c
    have hQ0 : (Q.label j ≐ zero) ∈ theory M x :=
      ipra_fact [hlab_Q, hQ_princ] => hlab_Q.eqTrans hQ_princ
    have hF1 := hiff_Q.mp hQ0
    exact ipra_fact [hj_tag, hF1] => hj_tag.eqSymm.eqTrans hF1
  · intro hrem1
    have hF1 : (inst2 F j (var 0) ≐ one) ∈ theory M x :=
      ipra_fact [hj_tag, hrem1] => hj_tag.eqTrans hrem1
    have hQ0 := hiff_Q.mpr hF1
    have hlab_Q : (Q.label j ≐ Q.label c_img.principal) ∈ theory M x :=
      ipra_fact [hQ0, hQ_princ] => hQ0.eqTrans hQ_princ.eqSymm
    have hlab_c := hlock.mpr hlab_Q
    exact ipra_fact [hlab_c, hc_princ] => hlab_c.eqTrans hc_princ

private theorem opaque_ordered_zeroLabel_iff_shifted
    {M : PRAModel} {x : M.V} {u : OrderProgram} {k r L H t : PTm 1} {F G : PTm 2}
    (ord_u : orderData u.E u.e u.d u.D ∈ theory M x)
    (pres_u : ClassPresentations M x u.enlarged.E u.enlarged.e u.enlarged.d u.enlarged.D k)
    (cong : (u.enlarged.tagImage F G).ProductCongruence M x k)
    (ht : lt t ((upperTable u.enlarged.E u.enlarged.e u.enlarged.d u.enlarged.D r L).orderedCount H one)
      ∈ theory M x) :
    let qE := u.enlarged
    let b := upperTable qE.E qE.e qE.d qE.D r L
    let c_ord := (b.orderedRows H).withPartners
    let c_img := qE.tagImage F G
    let m := c_ord.modulus t
    let T := c_ord.left t
    prime m ∈ theory M x ∧
    RationalIntegralBlocks.integerRect T qE.d one ∈ theory M x ∧
    (kernelDegree qE.E (identityMat qE.d) qE.d T m ≐ m) ∈ theory M x ∧
    (Foundations.WeightedSelection.selected M x (zeroLabelFilter (b.tagImage F G) c_ord) t (var 0) ↔
      (c_img.label (c_img.shifted T m c_img.principal) ≐ zero) ∈ theory M x) := by
  intro qE b c_ord c_img m T
  have hmax := OrderProgram.enlarged_maximal (p := u) ord_u
  have hideal : fullIdeal b.E b.A b.d ∈ theory M x :=
    ipra_fact [o := hmax.data] => order_ideal o
  have hcap := (euler_capacity (M := M) (x := x) qE.E qE.e qE.d qE.D
    (identityMat qE.d) r L (classSurfaceCost qE.e qE.d qE.D)).1
  have hmb := maximal_of_all (b := b) hmax.test
  obtain ⟨hpm, hdeg, hkern, _, _, _, _, _, hpair⟩ :=
    ordered_row_prime_degree_one hmax.data hideal hcap hmb ht
  have hiff := productCongruence_partner_zero_iff (img := c_img) hmax.data pres_u cong hpair
  refine ⟨hpm, hkern.integral, hdeg, ?_⟩
  rw [selected_zeroLabelFilter_iff_public]
  exact hiff.symm

/-- On ordered degree-1 rows of `upperTable` over `(pureQuadraticOrderProgram d).enlarged`
with prime modulus `m > 2`, `zeroLabelFilter` selects row `t` iff `m ≡ 1 (mod 4)`. -/
theorem pureQuadratic_ordered_zeroLabel_iff_modFour_one {M : PRAModel} {x : M.V}
    {c d r L H t : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (ht : lt t ((upperTable
      (pureQuadraticOrderProgram d).enlarged.E
      (pureQuadraticOrderProgram d).enlarged.e
      (pureQuadraticOrderProgram d).enlarged.d
      (pureQuadraticOrderProgram d).enlarged.D
      r L).orderedCount H one) ∈ theory M x)
    (hgt2 : lt two (((upperTable
      (pureQuadraticOrderProgram d).enlarged.E
      (pureQuadraticOrderProgram d).enlarged.e
      (pureQuadraticOrderProgram d).enlarged.d
      (pureQuadraticOrderProgram d).enlarged.D
      r L).orderedRows H).modulus t) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let G := orbitReader p.enlarged q.enlarged U k_q
    let b := upperTable q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D r L
    Foundations.WeightedSelection.selected M x
      (zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners) t (var 0) ↔
      (rem ((b.orderedRows H).modulus t) (two * two) ≐ one) ∈ theory M x := by
  intro p q k_p k_q ν U F G b
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x :=
    ipra_fact [hd1] => pureQuadratic_orderData hd1
  have pres_q := pureQuadratic_enlarged_multiple_two_ps ord_q
    (of_derivation (M := M) (x := x) .nil pos_four_ig)
  have cong : (q.enlarged.tagImage F G).ProductCongruence M x k_q :=
    imaginaryGenus_residueOrbit_productCongruence hd disc
  obtain ⟨hpm, hit, hdeg, hiff_sh⟩ :=
    opaque_ordered_zeroLabel_iff_shifted ord_q pres_q cong ht
  have hit2 : RationalIntegralBlocks.integerRect ((b.orderedRows H).withPartners.left t) two one
      ∈ theory M x :=
    (congrArg (fun d₀ => RationalIntegralBlocks.integerRect ((b.orderedRows H).withPartners.left t) d₀ one
      ∈ theory M x) (pureQuadratic_enlarged_d_eq_two_ps d)).mp hit
  have hdeg2 : (kernelDegree q.enlarged.E (identityMat two) two ((b.orderedRows H).withPartners.left t)
      ((b.orderedRows H).modulus t) ≐ (b.orderedRows H).modulus t) ∈ theory M x :=
    (congrArg (fun d₀ => (kernelDegree q.enlarged.E (identityMat d₀) d₀ ((b.orderedRows H).withPartners.left t)
      ((b.orderedRows H).modulus t) ≐ (b.orderedRows H).modulus t) ∈ theory M x)
      (pureQuadratic_enlarged_d_eq_two_ps d)).mp hdeg
  exact hiff_sh.trans (pureQuadratic_degreeOne_shifted_zero_iff_modFour_one hd disc hpm hgt2 hit2 hdeg2)

/-- Every `zeroLabelFilter`-selected ordered degree-1 row of `upperTable` with prime
modulus `m > d` (`prime d`, `d = 4c + 1`) satisfies both `m ≡ 1 (mod 4)` and `rb d m = 1`. -/
theorem pureQuadratic_ordered_zeroLabel_rb_one {M : PRAModel} {x : M.V}
    {c d r L H t : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (ht : lt t ((upperTable
      (pureQuadraticOrderProgram d).enlarged.E
      (pureQuadraticOrderProgram d).enlarged.e
      (pureQuadraticOrderProgram d).enlarged.d
      (pureQuadraticOrderProgram d).enlarged.D
      r L).orderedCount H one) ∈ theory M x)
    (hdm : lt d (((upperTable
      (pureQuadraticOrderProgram d).enlarged.E
      (pureQuadraticOrderProgram d).enlarged.e
      (pureQuadraticOrderProgram d).enlarged.d
      (pureQuadraticOrderProgram d).enlarged.D
      r L).orderedRows H).modulus t) ∈ theory M x)
    (hsel :
      let p := imaginaryGenusOrderProgram d
      let q := pureQuadraticOrderProgram d
      let k_p := classDenominator p.d p.enlarged.D
      let k_q := (two * two) * classDenominator two q.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
      let U := normReader p.enlarged q.enlarged ν two k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
      let G := orbitReader p.enlarged q.enlarged U k_q
      let b := upperTable q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D r L
      Foundations.WeightedSelection.selected M x
        (zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners) t (var 0)) :
    let b := upperTable
      (pureQuadraticOrderProgram d).enlarged.E
      (pureQuadraticOrderProgram d).enlarged.e
      (pureQuadraticOrderProgram d).enlarged.d
      (pureQuadraticOrderProgram d).enlarged.D r L
    (rem ((b.orderedRows H).modulus t) (two * two) ≐ one) ∈ theory M x ∧
    (rb d ((b.orderedRows H).modulus t) ≐ one) ∈ theory M x := by
  intro b
  let p := imaginaryGenusOrderProgram d
  let q := pureQuadraticOrderProgram d
  let k_p := classDenominator p.d p.enlarged.D
  let k_q := (two * two) * classDenominator two q.enlarged.D
  let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
  let U := normReader p.enlarged q.enlarged ν two k_p
  let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
  let G := orbitReader p.enlarged q.enlarged U k_q
  have hgt2 : lt two ((b.orderedRows H).modulus t) ∈ theory M x :=
    ipra_fact [hd, hdm] => lt_of_le_of_lt hd.andE₁ hdm
  have hmod4 := (pureQuadratic_ordered_zeroLabel_iff_modFour_one hd disc ht hgt2).mp hsel
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x :=
    ipra_fact [hd1] => pureQuadratic_orderData hd1
  have pres_q := pureQuadratic_enlarged_multiple_two_ps ord_q
    (of_derivation (M := M) (x := x) .nil pos_four_ig)
  have cong : (q.enlarged.tagImage F G).ProductCongruence M x k_q :=
    imaginaryGenus_residueOrbit_productCongruence hd disc
  obtain ⟨hpm, hit, hdeg, _⟩ := opaque_ordered_zeroLabel_iff_shifted ord_q pres_q cong ht
  have hit2 : RationalIntegralBlocks.integerRect ((b.orderedRows H).withPartners.left t) two one
      ∈ theory M x :=
    (congrArg (fun d₀ => RationalIntegralBlocks.integerRect ((b.orderedRows H).withPartners.left t) d₀ one
      ∈ theory M x) (pureQuadratic_enlarged_d_eq_two_ps d)).mp hit
  have hdeg2 : (kernelDegree q.enlarged.E (identityMat two) two ((b.orderedRows H).withPartners.left t)
      ((b.orderedRows H).modulus t) ≐ (b.orderedRows H).modulus t) ∈ theory M x :=
    (congrArg (fun d₀ => (kernelDegree q.enlarged.E (identityMat d₀) d₀ ((b.orderedRows H).withPartners.left t)
      ((b.orderedRows H).modulus t) ≐ (b.orderedRows H).modulus t) ∈ theory M x)
      (pureQuadratic_enlarged_d_eq_two_ps d)).mp hdeg
  have pk : PrimeKernel M x q.enlarged.E two ((b.orderedRows H).modulus t)
      ((b.orderedRows H).withPartners.left t) := by
    have hmax := OrderProgram.enlarged_maximal (p := q) ord_q
    have hideal : fullIdeal b.E b.A b.d ∈ theory M x :=
      ipra_fact [o := hmax.data] => order_ideal o
    have hcap := (euler_capacity (M := M) (x := x) q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D
      (identityMat q.enlarged.d) r L (classSurfaceCost q.enlarged.e q.enlarged.d q.enlarged.D)).1
    have hmb := maximal_of_all (b := b) hmax.test
    have hpk := (ordered_row_prime_degree_one hmax.data hideal hcap hmb ht).2.2.1
    exact (congrArg (fun d₀ => PrimeKernel M x q.enlarged.E d₀ ((b.orderedRows H).modulus t)
      ((b.orderedRows H).withPartners.left t)) (pureQuadratic_enlarged_d_eq_two_ps d)).mp hpk
  exact ⟨hmod4, pureQuadratic_degreeOne_modFour_one_rb_one hd disc hpm hdm hmod4 pk hdeg2⟩

end ZeroLabelCharacterization

-- ============================================================================
-- Section 2: Unconditional exponent-2 `euler_tags` upper bound
-- ============================================================================

section UnconditionalZeroLabelUpper

/-- Unconditional class-number-independent exponent-2 `euler_tags` upper bound on
`(pureQuadraticOrderProgram d).enlarged` (`prime d`, `d = 4c + 1`), eliminating `hsel`
by taking `W := zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners`. -/
theorem imaginaryGenus_zeroLabel_euler_tags_two {M : PRAModel} {x : M.V} {c d L : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (hL : le one L ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let G := orbitReader p.enlarged q.enlarged U k_q
    let c_img := q.enlarged.tagImage F G
    let H := pw two L
    let b := upperTable q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D c_img.card L
    let g := (b.orderedRows H).degreeTail
    let N := b.orderedCount H one
    let W₀ := zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners
    le (pw (weight g W₀ N (var 0)) two)
       (upperCoefficient q.enlarged.e q.enlarged.d q.enlarged.D c_img.card * L *
          pw (denominator g N (var 0)) two) ∈ theory M x := by
  intro p q k_p k_q ν U F G c_img H b g N W₀
  exact imaginaryGenus_euler_tags_two (W := W₀) hd disc hL
    (fun t _ _ hsel => (selected_zeroLabelFilter_iff_public (b.tagImage F G) (b.orderedRows H).withPartners t).mp hsel)

end UnconditionalZeroLabelUpper

-- ============================================================================
-- Section 3: Arbitrary-cutoff `Projects` contraction & two-sided exponent-2 sandwich
-- ============================================================================

section ArbitraryCutoffSandwich

/-- Generalization of `CyclicInclusion.selectedProjection_of_contracted_zero` from
`comparisonCut` to an arbitrary cutoff `L : PTm 1`. -/
theorem cyclicInclusion_projects_at_cutoff
    {M : PRAModel} {x : M.V} {s p : OrderProgram} {S P I n k_p B L : PTm 1} {F G : PTm 2}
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
    let u := p.enlarged
    let v := s.enlarged
    let H := pw two L
    let a := lowerTable v.E v.e v.d v.D H
    let b := upperTable u.E u.e u.d u.D (u.tagImage F G).card L
    Foundations.WeightedSelection.Projects M x
      (a.orderedRows a.v).degreeTail (modulusFilter B (a.orderedRows a.v))
      (b.orderedRows H).degreeTail (zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners)
      (contractionMatchMap (transportMatrix p s I) (a.orderedRows a.v) (b.orderedRows H)
        (b.orderedCount H one))
      (a.orderedCount a.v one) (b.orderedCount H one) n := by
  intro u v H a b
  let r := (u.tagImage F G).card
  let V_inc := transportMatrix p s I
  have hmax_p := OrderProgram.enlarged_maximal (p := p) c.inclusion.source
  have hmax_s := OrderProgram.enlarged_maximal (p := s) c.inclusion.target
  have cap_b := (euler_capacity (M := M) (x := x) u.E u.e u.d u.D (identityMat u.d) r L
    (classSurfaceCost u.e u.d u.D)).1
  have hrange := euler_range hmax_p.data (identityMat u.d) r L (classSurfaceCost u.e u.d u.D)
  exact classTable_contraction_projects hmax_s.data hmax_p.data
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
    hzero

private theorem opaque_label_zero_of_tag
    {M : PRAModel} {x : M.V} {s p : OrderProgram} {S P n k_s k_p r : PTm 1}
    {F₀ : PTm 2} {T m J : PTm 1}
    (ord_s : orderData s.enlarged.E s.enlarged.e s.enlarged.d s.enlarged.D ∈ theory M x)
    (ord_p : orderData p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D ∈ theory M x)
    (pres_p : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p)
    (t : NormTag M x p.enlarged.E p.enlarged.d r F₀)
    (hr : dvd r k_p ∈ theory M x)
    (hhom : ClassHom M x s.enlarged p.enlarged k_s k_p
      (normReader s.enlarged p.enlarged (cyclicReader s p (transportMatrix s s S) P n) n k_s))
    (itT : RationalIntegralBlocks.integerRect T s.enlarged.d one ∈ theory M x)
    (hm_pos : le one m ∈ theory M x)
    (hJ_full : fullIdeal p.enlarged.E J p.enlarged.d ∈ theory M x)
    (hwJ : (weight J p.enlarged.d ≐ m) ∈ theory M x)
    (hcop : (gcd r m ≐ one) ∈ theory M x)
    (hval : (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (htag : (inst2 (normReader s.enlarged p.enlarged
        (cyclicReader s p (transportMatrix s s S) P n) n k_s)
        (kernelAddress s.enlarged.E s.enlarged.e s.enlarged.d s.enlarged.D T m
          (classIndex s.enlarged.E s.enlarged.e s.enlarged.d s.enlarged.D (identityMat s.enlarged.d)))
        (var 0) ≐
      classIndex p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D J) ∈ theory M x) :
    let u := p.enlarged
    let v := s.enlarged
    let ν := cyclicReader s p (transportMatrix s s S) P n
    let U := normReader v u ν n k_s
    let img := u.tagImage (classResidueTag u.E u.e u.d u.D k_p F₀) (orbitReader v u U k_p)
    (img.label (classIndex u.E u.e u.d u.D J) ≐ zero) ∈ theory M x := by
  intro u v ν U img
  let idxJ := classIndex u.E u.e u.d u.D J
  have hJ_act : u.Active M x idxJ :=
    ipra_fact [ord_p, hJ_full] => (class_list ord_p hJ_full).andE₂.andE₁
  have hp_act : u.Active M x img.principal := ClassImage.principal_live (b := img) ord_p
  have hF_J : (inst2 img.F idxJ (var 0) ≐ inst2 img.F img.principal (var 0)) ∈ theory M x := by
    have h1 := t.index pres_p ord_p hr hJ_full (by
      ipra_derive [hwJ, hcop]; ipra_rw [hwJ] using [Gcd.congrGcd]; exact hcop)
    have h2 : (inst2 img.F img.principal (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x := by
      have hid_full := ipra_fact [ord_p] => order_ideal ord_p
      have hcop1 : (gcd r (weight (identityMat u.d) u.d) ≐ one) ∈ theory M x := by
        ipra_derive []
        ipra_rw [weight_id u.d] using [Gcd.congrGcd]
        exact coprime_one r
      have h1' := t.index pres_p ord_p hr hid_full hcop1
      ipra_derive [h1']
      ipra_rw [weight_id u.d] at h1' using [subst_inst2]
      exact h1'
    exact ipra_fact [h1, h2, hval, hwJ] =>
      (h1.eqTrans (congrInst2 F₀ hwJ (.eqRefl _))).eqTrans (hval.eqTrans h2.eqSymm)
  have hi_act : v.Active M x (kernelAddress v.E v.e v.d v.D T m
      (classIndex v.E v.e v.d v.D (identityMat v.d))) :=
    ipra_fact [ord_s, itT, hm_pos] =>
      (kernel_address ord_s itT hm_pos (class_list ord_s (order_ideal ord_s)).andE₂.andE₁).andE₂.andE₁
  have hG_J : (inst2 img.G idxJ (var 0) ≐ inst2 img.G img.principal (var 0)) ∈ theory M x :=
    (hhom.orbit_unit_iff hJ_act).mpr ⟨_, hi_act, ipra_fact [htag] => htag.eqSymm⟩
  have heq_lab := (ClassImage.equal_tags (b := img) ord_p hJ_act hp_act).mpr ⟨hF_J, hG_J⟩
  have hprinc : (img.label img.principal ≐ zero) ∈ theory M x :=
    ipra_fact [ord_p] => ClassImage.label_principal (b := img) ord_p
  exact ipra_fact [heq_lab, hprinc] => heq_lab.eqTrans hprinc

private theorem cyclicInclusion_residueOrbit_projects_at_cutoff
    {M : PRAModel} {x : M.V} {s p : OrderProgram} {S P I n k_s k_p r B L : PTm 1} {F₀ : PTm 2}
    (c : CyclicInclusion M x s p S P I n)
    (orig : matEq (matMul S I s.d s.d p.d) I s.d p.d ∈ theory M x)
    (pres_s : ClassPresentations M x s.enlarged.E s.enlarged.e s.enlarged.d s.enlarged.D k_s)
    (pres_p : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p)
    (t : NormTag M x p.enlarged.E p.enlarged.d r F₀)
    (hr : dvd r k_p ∈ theory M x)
    (cong :
      let ν := cyclicReader s p (transportMatrix s s S) P n
      let U := normReader s.enlarged p.enlarged ν n k_s
      (p.enlarged.tagImage
        (classResidueTag p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k_p F₀)
        (orbitReader s.enlarged p.enlarged U k_p)).ProductCongruence M x k_p)
    (htag_one : ∀ {T m : PTm 1},
      PrimeKernel M x s.enlarged.E s.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree s.enlarged.E (identityMat s.enlarged.d) s.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x) :
    let u := p.enlarged
    let v := s.enlarged
    let ν := cyclicReader s p (transportMatrix s s S) P n
    let U := normReader v u ν n k_s
    let F := classResidueTag u.E u.e u.d u.D k_p F₀
    let G := orbitReader v u U k_p
    let H := pw two L
    let a := lowerTable v.E v.e v.d v.D H
    let b := upperTable u.E u.e u.d u.D (u.tagImage F G).card L
    Foundations.WeightedSelection.Projects M x
      (a.orderedRows a.v).degreeTail (modulusFilter B (a.orderedRows a.v))
      (b.orderedRows H).degreeTail (zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners)
      (contractionMatchMap (transportMatrix p s I) (a.orderedRows a.v) (b.orderedRows H)
        (b.orderedCount H one))
      (a.orderedCount a.v one) (b.orderedCount H one) n := by
  intro u v ν U F G H a b
  have hord_s := (OrderProgram.enlarged_maximal (p := s) c.inclusion.target).data
  have hord_p := (OrderProgram.enlarged_maximal (p := p) c.inclusion.source).data
  have hhom : ClassHom M x v u k_s k_p U := c.cyclic.relativeNorm.classHom pres_s pres_p
  refine cyclicInclusion_projects_at_cutoff c orig pres_p cong ?_
  intro T W' R' m H' A' U' L' hkern hpair hpm hdeg hmod
  have hm_pos : le one m ∈ theory M x := ipra_fact [hpm] => le_of_lt hpm.andE₁
  let K := idealKernel v.E (identityMat v.d) v.d T m
  let J := contractedIdeal s p I K
  have hK_full : fullIdeal v.E K v.d ∈ theory M x :=
    ipra_fact [hord_s, it := hkern.integral, hm_pos] => kernel_full hord_s (order_ideal hord_s) it hm_pos
  have hJ_full : fullIdeal u.E J u.d ∈ theory M x := c.contracted hK_full
  have hwK : (weight K v.d ≐ m) ∈ theory M x :=
    ipra_fact [hord_s, it := hkern.integral, hm_pos, hdeg] => (order_kernel_weight hord_s it hm_pos).eqTrans hdeg
  have hprK : prime (weight K v.d) ∈ theory M x :=
    ipra_fact [hwK, hpm] => AnalyticNumberTheory.Valuation.prime_congr hwK.eqSymm hpm
  have hwJ : (weight J u.d ≐ m) ∈ theory M x :=
    ipra_fact [h1 := c.contract_index hK_full hprK, hwK] => h1.eqTrans hwK
  obtain ⟨hcop, hval⟩ := htag_one hkern hpm hdeg hmod
  have htag := c.prime_kernel_tag pres_s hpair (ipra_fact [hdeg, hpm] =>
    AnalyticNumberTheory.Valuation.prime_congr hdeg.eqSymm hpm)
  exact opaque_label_zero_of_tag hord_s hord_p pres_p t hr hhom hkern.integral hm_pos
    hJ_full hwJ hcop hval htag

/-- Arbitrary-cutoff multiplicity-2 `Projects` contraction from `ℤ[i] ⊗ ℤ[√(-d)]`
onto the `zeroLabelFilter`-selected degree-1 primes of `ℤ[√(-d)]` (`prime d`, `d = 4c + 1`,
`B := one`, `n := two`). -/
theorem imaginaryGenus_projects_at_cutoff {M : PRAModel} {x : M.V} {c d L : PTm 1}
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
    let H := pw two L
    let a := lowerTable p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D H
    let b := upperTable q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D (q.enlarged.tagImage F G).card L
    Foundations.WeightedSelection.Projects M x
      (a.orderedRows a.v).degreeTail (modulusFilter one (a.orderedRows a.v))
      (b.orderedRows H).degreeTail (zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners)
      (contractionMatchMap (transportMatrix q p (RationalFirstBlock.inclusion two two))
        (a.orderedRows a.v) (b.orderedRows H) (b.orderedCount H one))
      (a.orderedCount a.v one) (b.orderedCount H one) two := by
  intro p q k_p k_q ν U F G H a b
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd] => imaginaryGenus_orderData hd
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x :=
    ipra_fact [hd1] => pureQuadratic_orderData hd1
  have hdim : (p.d ≐ two * q.d) ∈ theory M x := of_derivation .nil (.eqRefl (two * two))
  have hup : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation .nil (imaginaryGenus_unit_eq d)
  have huq : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x :=
    of_derivation .nil (matEq_refl _ _ _)
  have htab := of_derivation (M := M) (x := x) .nil (imaginaryGenus_isQuadraticBlockTable (Γ := []) d)
  have cyc := quadraticBlock_cyclicInclusion (M := M) (x := x) (p := p) (q := q)
    (B := RationalBlockTriangular.matNeg (identityMat two) two two) ord_p ord_q hdim hup huq htab
  have pres_p := OrderProgram.enlarged_presentations (p := p) ord_p
  have pres_q := pureQuadratic_enlarged_multiple_two_ps ord_q (of_derivation .nil pos_four_ig)
  have h4k : dvd (two * two) k_q ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := classDenominator two q.enlarged.D) (.eqRefl _))
  have cong : (q.enlarged.tagImage F G).ProductCongruence M x k_q :=
    imaginaryGenus_residueOrbit_productCongruence hd disc
  refine cyclicInclusion_residueOrbit_projects_at_cutoff cyc
    (ipra_fact [hdim] => quadraticBlockInvolution_block_zero hdim)
    pres_p pres_q (pureQuadratic_modFour_normTag_enlarged_ps M x disc) h4k cong ?_
  intro T m hpk hpm hdeg hm_ge
  have hgt2m : lt two m ∈ theory M x := by
    ipra_derive [hm_ge]; exact lt_of_lt_of_le (le_of_eq_add (d := zero) (by ipra_ring)) hm_ge
  have hp2 : prime two ∈ theory M x := of_derivation .nil AnalyticNumberTheory.PhiLower.prime_two
  have hpow := rem_eq_one_of_primePowWitness p ord_p hpm hpk hdeg hp2 hgt2m
    (Supported.map (Supported.fact hd1) fun h => imaginaryGenus_primePowWitness h)
  have hmod4 : (rem m (two * two) ≐ one) ∈ theory M x :=
    ipra_fact [hpow] => (congrAp2 remF (.eqRefl m) pw_two_two_ps).eqSymm.eqTrans hpow
  have hcop : (gcd (two * two) m ≐ one) ∈ theory M x := by
    ipra_derive [hpm, hgt2m]
    have hne2 : _ ⊢[PRAAx] neg (m ≐ two) :=
      .impI (lt_irrefl two _ (lt_congr (.eqRefl two) Prf.hyp0 hgt2m.wk))
    exact coprime_four_of_odd (DiophantineNumberTheory.FermatTwoSquares.odd_of_prime_ne_two hpm hne2)
  refine ⟨hcop, ?_⟩
  rw [inst2_modFourTag_ps, inst2_modFourTag_ps]
  exact ipra_fact [hmod4] => hmod4.eqTrans rem_one_four_ps.eqSymm

/-- **Unconditional two-sided matched-exponent-2 Euler sandwich** on `upperTable` of
`(pureQuadraticOrderProgram d).enlarged` (`prime d`, `d = 4c + 1`) at every `L ≥ 1`:
both the lower bound (from `OrderProgram.euler_lower` on `ℤ[i] ⊗ ℤ[√(-d)]` pushed
along `imaginaryGenus_projects_at_cutoff`) and the upper bound (from
`imaginaryGenus_zeroLabel_euler_tags_two`) hold at the exact class-number-independent
exponent `two`. -/
theorem imaginaryGenus_zeroLabel_euler_sandwich_two {M : PRAModel} {x : M.V} {c d L : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (hL : le one L ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let G := orbitReader p.enlarged q.enlarged U k_q
    let c_img := q.enlarged.tagImage F G
    let H := pw two L
    let b := upperTable q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D c_img.card L
    let g := (b.orderedRows H).degreeTail
    let N := b.orderedCount H one
    let W₀ := zeroLabelFilter (b.tagImage F G) (b.orderedRows H).withPartners
    le (L * pw (denominator g N (var 0)) two)
       (lowerCoefficient p.enlarged.e p.enlarged.d p.enlarged.D one *
          pw (weight g W₀ N (var 0)) two) ∈ theory M x ∧
    le (pw (weight g W₀ N (var 0)) two)
       (upperCoefficient q.enlarged.e q.enlarged.d q.enlarged.D c_img.card * L *
          pw (denominator g N (var 0)) two) ∈ theory M x := by
  intro p q k_p k_q ν U F G c_img H b g N W₀
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd] => imaginaryGenus_orderData hd
  let a := lowerTable p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D H
  have hkeep : ∀ t, lt t (a.orderedCount a.v one) ∈ theory M x →
      le (two + one) ((a.orderedRows a.v).modulus t) ∈ theory M x →
      Foundations.WeightedSelection.selected M x (modulusFilter one (a.orderedRows a.v)) t (var 0) := by
    intro t _ hmod
    unfold Foundations.WeightedSelection.selected modulusFilter
    simp only [inst2, PTm.subst_monus, subst_inst1, Syn.subst_var,
      Matrix.cons_val_one, Matrix.cons_val_zero, inst1_var]
    exact hmod
  have lo := OrderProgram.euler_lower (p := p) (L := L) (B := one)
    (V := modulusFilter one (a.orderedRows a.v)) ord_p hkeep
  have proj := imaginaryGenus_projects_at_cutoff (L := L) hd disc
  exact ⟨proj.lower lo, imaginaryGenus_zeroLabel_euler_tags_two hd disc hL⟩

end ArbitraryCutoffSandwich

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
