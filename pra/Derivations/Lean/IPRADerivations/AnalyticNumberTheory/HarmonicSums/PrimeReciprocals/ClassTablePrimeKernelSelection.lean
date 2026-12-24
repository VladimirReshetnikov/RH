import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassProductTranslation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPermutation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DegreeOneFrobeniusSplitting
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderSelectedBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RankOnePrincipalClassAndPrimeKernels

/-! # Connecting `ClassTable` degree-1 prime kernels to `SelectedProjection`

Proves in embedded iPRA (outside `GRH/` and `Riemann/`):

1. `productCongruence_partner_zero_of_zero` and `productCongruence_partner_zero_iff`:
   in **arbitrary dimension** `d`, under `ClassPresentations` and `ProductCongruence`,
   a paired kernel `kernelPair E e d T S R m H I J L` fixes the label of the principal
   class on `T` if and only if it fixes the label on the partner `S`.
2. `classTable_partner_step_zero`: transfers a zero-label proof on `b.left t` directly
   to `b.withPartners.step t b.principal` (the exact form required by
   `OrderProgram.SelectedProjection`).
3. `ordered_row_prime_degree_one`: for any `t < b.orderedCount B one` in a valid
   `ClassTable` over a maximal order, extracts `prime (c.modulus t)`,
   `c.degree t ≐ c.modulus t`, `PrimeKernel ... (c.left t)`, and the paired `kernelPair`
   with `c.right t`.
4. Concrete zero-label and `SelectedProjection` corollaries on the Gaussian (`ℤ[i]`)
   and imaginary quadratic (`𝒪_{-d}`, `d` odd prime, `d + 1 = 4c`) maximal overorders:
   - `binaryZero_ordered_step_zero` (discharges `m ≡ 1 mod 4` unconditionally via
     `DegreeOneFrobeniusSplitting.rem_eq_one_of_primePowWitness` and
     `PrimePowWitness.binary` — only `lt two m` is needed!),
   - `binaryZero_selectedProjection_euler`, `binaryZero_selectedProjection_card_le`,
   - `quadratic_ordered_step_zero`,
   - `quadratic_selectedProjection_euler`, `quadratic_selectedProjection_card_le`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalFirstBlock (projection)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: General partner zero-label transfer (arbitrary dimension)
-- ============================================================================

/-- Under `ClassPresentations` and `ProductCongruence`, if the first multiplier `T`
of a `kernelPair` gives label `zero` on the principal class, then its partner `S`
also gives label `zero`. -/
theorem productCongruence_partner_zero_of_zero
    {M : PRAModel} {x : M.V} {img : ClassImage}
    {k T S R m H I J L : PTm 1}
    (ord : orderData img.E img.e img.d img.D ∈ theory M x)
    (pres : ClassPresentations M x img.E img.e img.d img.D k)
    (cong : img.ProductCongruence M x k)
    (pair : kernelPair img.E img.e img.d T S R m H I J L ∈ theory M x)
    (h0 : (img.label (img.shifted T m img.principal) ≐ zero) ∈ theory M x) :
    (img.label (img.shifted S m img.principal) ≐ zero) ∈ theory M x := by
  have hP := ClassImage.principal_live (b := img) ord
  have hT := ClassImage.shifted_live ord pair hP
  have hrev := ipra_fact [ord, pair] => kernelPair_swap ord.andE₁.andE₁ pair
  have hS := ClassImage.shifted_live ord hrev hP
  have heqTP : (img.label (img.shifted T m img.principal) ≐ img.label img.principal) ∈ theory M x :=
    ipra_fact [ord, h0] => h0.eqTrans (ClassImage.label_principal (b := img) ord).eqSymm
  have hcong := cong hS hT hP heqTP
  have hL1 := ClassImage.shifted_product ord pres hrev hT
  have hL2 := ipra_fact [ord, hrev, hP] => kernel_undo ord hrev hP
  have hL : (img.label (img.times k (img.shifted S m img.principal) (img.shifted T m img.principal)) ≐
      img.label img.principal) ∈ theory M x :=
    img.label_congr (ipra_fact [hL1, hL2] => hL1.eqTrans hL2)
  have hR : (img.label (img.times k (img.shifted S m img.principal) img.principal) ≐
      img.label (img.shifted S m img.principal)) ∈ theory M x :=
    img.label_congr (ClassImage.shifted_product ord pres hrev hP)
  exact ipra_fact [ord, hL, hcong, hR] =>
    hR.eqSymm.eqTrans (hcong.eqSymm.eqTrans (hL.eqTrans (ClassImage.label_principal (b := img) ord)))

/-- Symmetry of the zero-label condition across both multipliers of a `kernelPair`. -/
theorem productCongruence_partner_zero_iff
    {M : PRAModel} {x : M.V} {img : ClassImage}
    {k T S R m H I J L : PTm 1}
    (ord : orderData img.E img.e img.d img.D ∈ theory M x)
    (pres : ClassPresentations M x img.E img.e img.d img.D k)
    (cong : img.ProductCongruence M x k)
    (pair : kernelPair img.E img.e img.d T S R m H I J L ∈ theory M x) :
    (img.label (img.shifted T m img.principal) ≐ zero) ∈ theory M x ↔
    (img.label (img.shifted S m img.principal) ≐ zero) ∈ theory M x :=
  ⟨productCongruence_partner_zero_of_zero ord pres cong pair,
   productCongruence_partner_zero_of_zero ord pres cong
     (ipra_fact [ord, pair] => kernelPair_swap ord.andE₁.andE₁ pair)⟩

/-- Transfer a zero-label proof on `b.left t` directly to `b.step t b.principal`. -/
theorem classTable_partner_step_zero
    {M : PRAModel} {x : M.V} {b : ClassTable} {J t k : PTm 1} {F G : PTm 2}
    (h : b.Valid M x J)
    (pres : ClassPresentations M x b.E b.e b.d b.D k)
    (cong : (b.tagImage F G).ProductCongruence M x k)
    (ht : lt t J ∈ theory M x)
    (h0 : ((b.tagImage F G).label
      ((b.tagImage F G).shifted (b.left t) (b.modulus t) (b.tagImage F G).principal) ≐ zero)
      ∈ theory M x) :
    ((b.tagImage F G).label (b.step t b.principal) ≐ zero) ∈ theory M x := by
  obtain ⟨_, _, _, _, _, pair⟩ := h.pair t ht
  exact productCongruence_partner_zero_of_zero h.ord pres cong pair h0

-- ============================================================================
-- Section 2: Extracting prime degree-1 rows from an ordered `ClassTable`
-- ============================================================================

/-- Every index `t < b.orderedCount B one` in the partner-completed ordered rows
gives a prime modulus, degree equal to that modulus, a `PrimeKernel` on `left t`,
and a valid `kernelPair` with `right t`. -/
theorem ordered_row_prime_degree_one
    {M : PRAModel} {x : M.V} {b : ClassTable} {B t : PTm 1}
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (a : fullIdeal b.E b.A b.d ∈ theory M x)
    (cap : le (tableFactor b.e b.d b.D) b.C ∈ theory M x)
    (hmax : b.MaximalBelow M x)
    (ht : lt t (b.orderedCount B one) ∈ theory M x) :
    let c := (b.orderedRows B).withPartners
    prime (c.modulus t) ∈ theory M x ∧
    (c.degree t ≐ c.modulus t) ∈ theory M x ∧
    PrimeKernel M x c.E c.d (c.modulus t) (c.left t) ∧
    ∃ R H I J L, kernelPair c.E c.e c.d (c.left t) (c.right t) R (c.modulus t) H I J L ∈ theory M x := by
  intro c
  have hlt2 : lt t (b.orderedCount B two) ∈ theory M x :=
    ipra_fact [ht, hcut := ordered_cut b B] => lt_of_lt_of_le ht hcut
  have hlt3 : lt t (b.orderedCount B (succ two)) ∈ theory M x := ordered_inside hlt2
  have hlist := ordered_list ord B
  have hvalid := ordered_valid ord a cap hmax B
  have hdeg : (c.degree t ≐ c.modulus t) ∈ theory M x :=
    ((ordered_first_iff ord hlt3).mp ht).2.1
  exact ⟨hlist.modulus t hlt3, hdeg, hlist.kernel t hlt3, hvalid.pair t hlt3⟩

/-- General opaque-`OrderProgram` bridge from a zero-label hypothesis on the first
multiplier `T` of a degree-1 prime kernel to the partner step `step t b.principal`
required by `OrderProgram.SelectedProjection`. Keeping `p` and `q` opaque prevents
unfolding `OrderProgram.enlarged` and `sieveCutoff` during unification. -/
theorem orderProgram_ordered_step_zero
    {M : PRAModel} {x : M.V} {p q : OrderProgram}
    {F₀ ν : PTm 2} {n' k r L B t : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (cong : (p.enlarged.normTags q.enlarged F₀ ν n' k).ProductCongruence M x k)
    (ht : lt t ((upperTable p.enlarged.E p.enlarged.e p.d p.enlarged.D r L).orderedCount B one) ∈ theory M x)
    (hzero : ∀ {T W R m H' A U L' : PTm 1},
      PrimeKernel M x p.enlarged.E p.d m T →
      kernelPair p.enlarged.E p.enlarged.e p.d T W R m H' A U L' ∈ theory M x →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x →
      (m ≐ ((upperTable p.enlarged.E p.enlarged.e p.d p.enlarged.D r L).orderedRows B).modulus t) ∈ theory M x →
      ((p.enlarged.normTags q.enlarged F₀ ν n' k).label
        ((p.enlarged.normTags q.enlarged F₀ ν n' k).shifted T m
          (p.enlarged.normTags q.enlarged F₀ ν n' k).principal) ≐ zero) ∈ theory M x) :
    let b := upperTable p.enlarged.E p.enlarged.e p.d p.enlarged.D r L
    let F := classResidueTag p.enlarged.E p.enlarged.e p.d p.enlarged.D k F₀
    let G := normReader p.enlarged q.enlarged ν n' k
    ((b.tagImage F G).label ((b.orderedRows B).withPartners.step t b.principal) ≐ zero)
      ∈ theory M x := by
  intro b F G
  have hmax := OrderProgram.enlarged_maximal (p := p) ord
  have hideal : fullIdeal b.E b.A b.d ∈ theory M x :=
    ipra_fact [o := hmax.data] => order_ideal o
  have hcap := (euler_capacity (M := M) (x := x) p.enlarged.E p.enlarged.e p.d p.enlarged.D
    (identityMat p.d) r L (classSurfaceCost p.enlarged.e p.d p.enlarged.D)).1
  have hmb := maximal_of_all (b := b) hmax.test
  obtain ⟨hpm, hdeg, hkern, R, H', I, J, L', hpair⟩ :=
    ordered_row_prime_degree_one hmax.data hideal hcap hmb ht
  have hleft0 := hzero hkern hpair hpm hdeg (of_derivation .nil (.eqRefl _))
  exact productCongruence_partner_zero_of_zero hmax.data pres cong hpair hleft0

-- ============================================================================
-- Section 3: Gaussian (`ℤ[i]`) ordered degree-1 selection and `SelectedProjection`
-- ============================================================================

/-- On the Gaussian maximal overorder, every ordered degree-1 row `t < b.orderedCount B one`
with prime modulus `m > 2` automatically satisfies `m ≡ 1 (mod 4)` (via
`DegreeOneFrobeniusSplitting`) and has joint mod-4 and relative-norm label `zero` on
`step t b.principal`. -/
theorem binaryZero_ordered_step_zero
    {M : PRAModel} {x : M.V} {r L B t : PTm 1}
    (ht : lt t ((upperTable
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.E
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.e
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).d
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.D
      r L).orderedCount B one) ∈ theory M x)
    (hgt2 : lt two (((upperTable
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.E
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.e
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).d
      (traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one).enlarged.D
      r L).orderedRows B).modulus t) ∈ theory M x) :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    let k := (two * two) * classDenominator p.d p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
    let b := upperTable p.enlarged.E p.enlarged.e p.d p.enlarged.D r L
    let F := classResidueTag p.enlarged.E p.enlarged.e p.d p.enlarged.D k modFourTag
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    ((b.tagImage F G).label ((b.orderedRows B).withPartners.step t b.principal) ≐ zero)
      ∈ theory M x := by
  intro B₀ p k ν b F G
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    of_derivation .nil binaryZero_orderData
  have h4pos : le one (two * two) ∈ theory M x :=
    of_derivation .nil (Common.one_le_mul two two Common.one_le_two Common.one_le_two)
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord h4pos
  have h4k : dvd (two * two) k ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := classDenominator p.d p.enlarged.D) (.eqRefl _))
  refine orderProgram_ordered_step_zero (p := p) (q := seedOrderProgram) (F₀ := modFourTag)
    (ν := ν) (n' := two) (k := k) hord pres
    ((binaryZero_relativeNorm M x).product_congruence
      (binaryZero_enlarged_normTag_at_dim M x) pres h4k) ht ?_
  intro T W R m H' A U L' hkern hpair hpm hdeg hm_eq
  have hgt2m : lt two m ∈ theory M x :=
    ipra_fact [hgt2, hm_eq] => lt_congr (.eqRefl two) hm_eq.eqSymm hgt2
  have hmod4 : (rem m (two * two) ≐ one) ∈ theory M x := by
    have hp2 : prime two ∈ theory M x := of_derivation .nil AnalyticNumberTheory.PhiLower.prime_two
    have hpow := rem_eq_one_of_primePowWitness p hord hpm hkern hdeg hp2 hgt2m
      (Supported.pure fun _ => PrimePowWitness.binary zero)
    have hpw2 : (pw two (succ (succ zero)) ≐ two * two) ∈ theory M x :=
      of_derivation .nil ((pw_succ two (succ zero)).eqTrans
        (congrMul ((pw_succ two zero).eqTrans
          ((congrMul (pw_zero two) (.eqRefl two)).eqTrans (one_mul two))) (.eqRefl two)))
    exact ipra_fact [hpow, hpw2] => (congrAp2 remF (.eqRefl m) hpw2).eqSymm.eqTrans hpow
  have hpdeg : prime (kernelDegree p.enlarged.E (identityMat p.d) p.d T m) ∈ theory M x := by
    ipra_derive [hpm, hdeg]
    exact AnalyticNumberTheory.Valuation.prime_congr hdeg.eqSymm hpm
  have hmod4deg : (rem (kernelDegree p.enlarged.E (identityMat p.d) p.d T m) (two * two) ≐ one) ∈ theory M x := by
    ipra_derive [hmod4, hdeg]
    exact (congrAp2 remF hdeg (.eqRefl (two * two))).eqTrans hmod4
  exact binaryZero_prime_kernel_zero M x hpair hpdeg hmod4deg

/-- Instantiate `SelectedProjection.euler` on the Gaussian maximal overorder with
automatic `ClassPresentations` and `ProductCongruence`. -/
theorem binaryZero_selectedProjection_euler
    {M : PRAModel} {x : M.V} {q : OrderProgram} {B n : PTm 1}
    (proj :
      let B₀ := TraceOrder.binary (zero : PTm 1)
      let p := traceToOrderProgram B₀ one
      let k := (two * two) * classDenominator p.d p.enlarged.D
      let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
      let F := classResidueTag p.enlarged.E p.enlarged.e p.d p.enlarged.D k modFourTag
      let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
      p.SelectedProjection q M x F G B n) :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    let k := (two * two) * classDenominator p.d p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e p.d p.enlarged.D k modFourTag
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    p.EulerProjection q M x F G ((p.enlarged.tagImage F G).productTag k F)
      ((p.enlarged.tagImage F G).productTag k G) B n := by
  intro B₀ p k ν F G
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    of_derivation .nil binaryZero_orderData
  have h4pos : le one (two * two) ∈ theory M x :=
    of_derivation .nil (Common.one_le_mul two two Common.one_le_two Common.one_le_two)
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord h4pos
  exact proj.euler hord pres (binaryZero_auto_normTags_productCongruence M x)

/-- Instantiate `SelectedProjection.card_le` on the Gaussian maximal overorder with
automatic `ClassPresentations` and `ProductCongruence`. -/
theorem binaryZero_selectedProjection_card_le
    {M : PRAModel} {x : M.V} {q : OrderProgram} {B n : PTm 1}
    (ext : orderData q.E q.e q.d q.D ∈ theory M x)
    (proj :
      let B₀ := TraceOrder.binary (zero : PTm 1)
      let p := traceToOrderProgram B₀ one
      let k := (two * two) * classDenominator p.d p.enlarged.D
      let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
      let F := classResidueTag p.enlarged.E p.enlarged.e p.d p.enlarged.D k modFourTag
      let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
      p.SelectedProjection q M x F G B n) :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    let k := (two * two) * classDenominator p.d p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e p.d p.enlarged.D k modFourTag
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    le (p.enlarged.tagImage F G).card n ∈ theory M x := by
  intro B₀ p k ν F G
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    of_derivation .nil binaryZero_orderData
  have h4pos : le one (two * two) ∈ theory M x :=
    of_derivation .nil (Common.one_le_mul two two Common.one_le_two Common.one_le_two)
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord h4pos
  exact proj.card_le hord ext pres (binaryZero_auto_normTags_productCongruence M x)

-- ============================================================================
-- Section 4: Imaginary quadratic (`𝒪_{-d}`) ordered degree-1 selection
-- ============================================================================

/-- On an imaginary quadratic maximal overorder (`d` odd prime, `d + 1 = 4c`), every
ordered degree-1 row `t < b.orderedCount B one` whose prime modulus `m` satisfies
`gcd d m = 1` and `rb d m = 1` has joint Legendre-symbol and relative-norm label
`zero` on `step t b.principal`. -/
theorem quadratic_ordered_step_zero
    {M : PRAModel} {x : M.V} {c d r L B t : PTm 1}
    (hd : prime d ∈ theory M x)
    (hodd : (par d ≐ one) ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x)
    (ht : lt t ((upperTable
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.E
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.e
      two
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.D
      r L).orderedCount B one) ∈ theory M x)
    (hcop : (gcd d (((upperTable
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.E
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.e
      two
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.D
      r L).orderedRows B).modulus t) ≐ one) ∈ theory M x)
    (hleg : (rb d (((upperTable
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.E
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.e
      two
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.D
      r L).orderedRows B).modulus t) ≐ one) ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let b := upperTable p.enlarged.E p.enlarged.e two p.enlarged.D r L
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    ((b.tagImage F G).label ((b.orderedRows B).withPartners.step t b.principal) ≐ zero)
      ∈ theory M x := by
  intro p k ν b F G
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  have hdpos : le one d ∈ theory M x := by
    ipra_derive [hd]; exact le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have hdk : dvd d k ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := classDenominator two p.enlarged.D) (.eqRefl _))
  refine orderProgram_ordered_step_zero (p := p) (q := seedOrderProgram) (F₀ := legendreNormTag d)
    (ν := ν) (n' := two) (k := k) hord pres
    ((quadratic_relativeNorm M x disc).product_congruence
      (quadratic_enlarged_normTag M x hd hodd disc) pres hdk) ht ?_
  intro T W R m H' A U L' _ hpair hpm hdeg hm_eq
  have hcopm : (gcd d m ≐ one) ∈ theory M x :=
    ipra_fact [hcop, hm_eq] => (Gcd.congrGcd (.eqRefl d) hm_eq).eqTrans hcop
  have hlegm : (rb d m ≐ one) ∈ theory M x := by
    ipra_derive [hleg, hm_eq]
    exact (congrMonus (.eqRefl one) (congrAp2 _ (.eqRefl d) (congrPairT (.eqRefl d) hm_eq))).eqTrans hleg
  have hpdeg : prime (kernelDegree p.enlarged.E (identityMat two) two T m) ∈ theory M x := by
    ipra_derive [hpm, hdeg]
    exact AnalyticNumberTheory.Valuation.prime_congr hdeg.eqSymm hpm
  have hcopdeg : (gcd d (kernelDegree p.enlarged.E (identityMat two) two T m) ≐ one) ∈ theory M x := by
    ipra_derive [hcopm, hdeg]
    exact (Gcd.congrGcd (.eqRefl d) hdeg).eqTrans hcopm
  have hlegdeg : (rb d (kernelDegree p.enlarged.E (identityMat two) two T m) ≐ one) ∈ theory M x := by
    ipra_derive [hlegm, hdeg]
    exact (congrMonus (.eqRefl one) (congrAp2 _ (.eqRefl d) (congrPairT (.eqRefl d) hdeg))).eqTrans hlegm
  exact quadratic_prime_kernel_zero M x hd hodd disc hpair hpdeg hcopdeg hlegdeg

/-- Instantiate `SelectedProjection.euler` on an imaginary quadratic maximal overorder
with automatic `ClassPresentations` and `ProductCongruence`. -/
theorem quadratic_selectedProjection_euler
    {M : PRAModel} {x : M.V} {q : OrderProgram} {c d B n : PTm 1}
    (hd : prime d ∈ theory M x)
    (hodd : (par d ≐ one) ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x)
    (proj :
      let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
      let k := d * classDenominator two p.enlarged.D
      let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
        (projection two one) two
      let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
      let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
      p.SelectedProjection q M x F G B n) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    p.EulerProjection q M x F G ((p.enlarged.tagImage F G).productTag k F)
      ((p.enlarged.tagImage F G).productTag k G) B n := by
  intro p k ν F G
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  have hdpos : le one d ∈ theory M x := by
    ipra_derive [hd]; exact le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  exact proj.euler hord pres (quadratic_auto_normTags_productCongruence M x hd hodd disc)

/-- Instantiate `SelectedProjection.card_le` on an imaginary quadratic maximal overorder
with automatic `ClassPresentations` and `ProductCongruence`. -/
theorem quadratic_selectedProjection_card_le
    {M : PRAModel} {x : M.V} {q : OrderProgram} {c d B n : PTm 1}
    (hd : prime d ∈ theory M x)
    (hodd : (par d ≐ one) ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x)
    (ext : orderData q.E q.e q.d q.D ∈ theory M x)
    (proj :
      let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
      let k := d * classDenominator two p.enlarged.D
      let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
        (projection two one) two
      let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
      let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
      p.SelectedProjection q M x F G B n) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    le (p.enlarged.tagImage F G).card n ∈ theory M x := by
  intro p k ν F G
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  have hdpos : le one d ∈ theory M x := by
    ipra_derive [hd]; exact le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  exact proj.card_le hord ext pres (quadratic_auto_normTags_productCongruence M x hd hodd disc)

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
