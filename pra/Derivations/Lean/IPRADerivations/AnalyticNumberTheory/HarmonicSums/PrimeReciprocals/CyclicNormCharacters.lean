import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveLogAlgebra
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicCharacterPlaces
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.EnlargedClassQuotients
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormTags

/-! # Cyclic norm characters and concrete `OnClasses` realizations

Packages an additive character `F : PTm 2` modulo `R ≥ 1` on units prime to `r`
that vanishes on principal norms `ElementNorm D x E d u`. From any such
`CyclicNormCharacter`, this module automatically produces:

- a `NormTag D x E d r F` (`toNormTag`) via `rem_add_right_cancel_of_lt`,
- a `ProductCongruence` on `P.enlarged.values (characterResidueTag P l F)`,
- the first concrete `CyclicCharacter.OnClasses` instance in the library
  (`onEnlargedValues` and `onEnlargedValues_canonical`),
- the cardinality bound `card ≤ R` (`card_le` and `card_le_canonical`),
- represented quotients and `dvd_indexOrder` for trace orders,
- `Voronoi.primeZeros` (`primeZeros`) and `dvd_term_mul_succ` via
  `OnClasses.primeZeros` and `Voronoi.term_of_generator`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData RowGenerator)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (rem_add_right_cancel_of_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ScalarCocycle (conjugates step)
open LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix (term)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi (SplitFamily imageScale term_of_generator)
open LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors (multiplier)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.Foundations.GeneratedModels (injection_le of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs)

/-- An additive character modulo `R ≥ 1` on units prime to `r` that vanishes
on principal norms of `(E, d)`. -/
structure CyclicNormCharacter (D : PRAModel) (x : D.V) (E d r R : PTm 1) (F : PTm 2) : Prop where
  posR : le one R ∈ theory D x
  oneF : (inst2 F one (var 0) ≐ zero) ∈ theory D x
  reducedF : ∀ {u}, (gcd r u ≐ one) ∈ theory D x → lt (inst2 F u (var 0)) R ∈ theory D x
  addF : ∀ {u v}, (gcd r u ≐ one) ∈ theory D x → (gcd r v ≐ one) ∈ theory D x →
    (inst2 F (u * v) (var 0) ≐ rem (inst2 F u (var 0) + inst2 F v (var 0)) R) ∈ theory D x
  principalF : ∀ {u}, (gcd r u ≐ one) ∈ theory D x → ElementNorm D x E d u →
    (inst2 F u (var 0) ≐ zero) ∈ theory D x

/-- Residue tag on the computed maximal overorder `P.enlarged`. -/
def characterResidueTag (P : OrderProgram) (l : PTm 1) (F : PTm 2) : PTm 2 :=
  classResidueTag P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l F

/-- Class image of the residue tag on `P.enlarged`. -/
def characterValues (P : OrderProgram) (l : PTm 1) (F : PTm 2) : ClassImage :=
  P.enlarged.values (characterResidueTag P l F)

/-- Canonical value reader for `characterValues P l F`. -/
def characterReader (P : OrderProgram) (l : PTm 1) (F : PTm 2) : PTm 2 :=
  P.enlarged.imageReader (characterResidueTag P l F)

/-- Canonical presentation modulus `r * classDenominator P.enlarged.d P.enlarged.D`. -/
def canonicalCharacterModulus (P : OrderProgram) (r : PTm 1) : PTm 1 :=
  r * classDenominator P.enlarged.d P.enlarged.D

variable {D : PRAModel} {x : D.V} {E d r R l c : PTm 1} {F : PTm 2} {P : OrderProgram}

/-- Every `CyclicNormCharacter` induces a `NormTag` by modular addition cancellation. -/
theorem CyclicNormCharacter.toNormTag (hom : CyclicNormCharacter D x E d r R F) :
    NormTag D x E d r F where
  principal := fun hu hn => by
    have h1 := hom.principalF hu hn
    have h2 := hom.oneF
    exact ipra_fact [h1, h2] => h1.eqTrans h2.eqSymm
  mul_iff := fun hu hv hw => by
    constructor
    · intro heq
      have hru := hom.reducedF hu
      have hrv := hom.reducedF hv
      have hmu := hom.addF hu hw
      have hmv := hom.addF hv hw
      ipra_derive [hru, hrv, hmu, hmv, heq]
      exact rem_add_right_cancel_of_lt hru hrv (hmu.eqSymm.eqTrans (heq.eqTrans hmv))
    · intro heq
      have hmu := hom.addF hu hw
      have hmv := hom.addF hv hw
      ipra_derive [hmu, hmv, heq]
      exact hmu.eqTrans ((rem_of_eq (congrAdd heq (.eqRefl _))).eqTrans hmv.eqSymm)

/-- The residue tag sends the principal class of `P.enlarged` to `0`. -/
theorem CyclicNormCharacter.residue_principal_zero
    (hom : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (pres : ClassPresentations D x P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D x) :
    (inst2 (characterResidueTag P l F) (characterValues P l F).principal (var 0) ≐ zero)
      ∈ theory D x := by
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D x :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  have o : fullIdeal P.enlarged.E (RationalMatrixAlgebra.identityMat P.enlarged.d) P.enlarged.d
      ∈ theory D x :=
    ipra_fact [ordE] => order_ideal ordE
  have cop : (gcd r (weight (RationalMatrixAlgebra.identityMat P.enlarged.d) P.enlarged.d) ≐ one)
      ∈ theory D x :=
    of_derivation .nil ((Gcd.congrGcd (.eqRefl r) (RationalCosetCode.weight_id P.enlarged.d)).eqTrans
      (coprime_one r))
  have idx := hom.toNormTag.index pres ordE hr o cop
  have oneF := hom.oneF
  change (inst2 (classResidueTag P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l F)
    (classIndex P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D
      (RationalMatrixAlgebra.identityMat P.enlarged.d)) (var 0) ≐ zero) ∈ theory D x
  ipra_derive [idx, oneF]
  exact idx.eqTrans ((congrInst2 F (RationalCosetCode.weight_id P.enlarged.d) (.eqRefl _)).eqTrans oneF)

/-- Multiplication congruence for `characterValues P l F` on `P.enlarged`. -/
theorem CyclicNormCharacter.values_productCongruence
    (hom : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (pres : ClassPresentations D x P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D x) :
    (characterValues P l F).ProductCongruence D x l := by
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D x :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  intro a u v ha hu hv heq
  exact OrderProgram.values_congruence (p := P.enlarged) ordE pres
    (hom.toNormTag.congruence pres ordE hr) ha hu hv heq

/-- Concrete `OnClasses` instance on `characterValues P l F` with reader `characterReader P l F`. -/
theorem CyclicNormCharacter.onEnlargedValues
    (hom : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (pres : ClassPresentations D x P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D x) :
    OnClasses D x (characterValues P l F) l (characterReader P l F) R := by
  let G := characterResidueTag P l F
  let b := characterValues P l F
  let χ := characterReader P l F
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D x :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  refine ⟨?_, ?_, ?_⟩
  · have live : b.Live D x b.principal := ClassImage.principal_live (b := b) ordE
    have lp : (b.label b.principal ≐ zero) ∈ theory D x :=
      ipra_fact [ordE] => ClassImage.label_principal (b := b) ordE
    have rd := OrderProgram.image_read (p := P.enlarged) ordE G live
    have pz := hom.residue_principal_zero ord pres hr
    ipra_derive [lp, rd, pz]
    exact (congrInst2 χ lp.eqSymm (.eqRefl _)).eqTrans (rd.eqTrans pz)
  · intro a ha
    have rd := OrderProgram.image_read (p := P.enlarged) ordE G ha
    have cop := (pres.coprime ordE ha hr).1
    have hlt := hom.reducedF cop
    change lt (inst2 χ (b.label a) (var 0)) R ∈ theory D x
    rw [show inst2 G a (var 0) = inst2 F (classCofactor P.enlarged.E P.enlarged.e P.enlarged.d
      P.enlarged.D l a) (var 0) from classResidueTag_at _ _ _ _ _ _ _] at rd
    ipra_derive [rd, hlt]
    exact lt_congr rd.eqSymm (.eqRefl R) hlt
  · intro a u ha hu
    have hprod := pres.active ordE ha hu
    have rda := OrderProgram.image_read (p := P.enlarged) ordE G ha
    have rdu := OrderProgram.image_read (p := P.enlarged) ordE G hu
    have rdp := OrderProgram.image_read (p := P.enlarged) ordE G hprod
    have htag := hom.toNormTag.product pres ordE hr ha hu
    have hadd := hom.addF (pres.coprime ordE ha hr).1 (pres.coprime ordE hu hr).1
    rw [show inst2 G a (var 0) = inst2 F (classCofactor P.enlarged.E P.enlarged.e P.enlarged.d
      P.enlarged.D l a) (var 0) from classResidueTag_at _ _ _ _ _ _ _] at rda
    rw [show inst2 G u (var 0) = inst2 F (classCofactor P.enlarged.E P.enlarged.e P.enlarged.d
      P.enlarged.D l u) (var 0) from classResidueTag_at _ _ _ _ _ _ _] at rdu
    rw [show inst2 G (classTimes P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l a u) (var 0) =
      inst2 F (classCofactor P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l
        (classTimes P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l a u)) (var 0) from
      classResidueTag_at _ _ _ _ _ _ _] at rdp
    ipra_derive [rda, rdu, rdp, htag, hadd]
    exact rdp.eqTrans (htag.eqTrans (hadd.eqTrans
      (rem_of_eq (congrAdd rda.eqSymm rdu.eqSymm))))

/-- The cyclic character image on `P.enlarged` has cardinality at most `R`. -/
theorem CyclicNormCharacter.card_le
    (hom : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (pres : ClassPresentations D x P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l)
    (hr : dvd r l ∈ theory D x) :
    le (characterValues P l F).card R ∈ theory D x := by
  let G := characterResidueTag P l F
  let b := characterValues P l F
  let χ := characterReader P l F
  have ordE : orderData P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D ∈ theory D x :=
    ipra_fact [ord] => OrderProgram.enlarged_data (p := P) ord
  refine injection_le χ (var 0) ?_ ?_
  · intro i hi
    obtain ⟨live, _⟩ := ClassImage.at_index (d := b) ordE hi
    rw [show inst2 χ i (var 0) = inst2 G (b.decode i) (var 0) from
      OrderProgram.image_at P.enlarged G i]
    rw [show inst2 G (b.decode i) (var 0) =
      inst2 F (classCofactor P.enlarged.E P.enlarged.e P.enlarged.d P.enlarged.D l (b.decode i))
        (var 0) from classResidueTag_at _ _ _ _ _ _ _]
    exact hom.reducedF (pres.coprime ordE live hr).1
  · intro i j hi hj heq
    exact OrderProgram.image_injective (p := P.enlarged) ordE hi hj heq

/-- Canonical-modulus `OnClasses` instance using `OrderProgram.enlarged_multiple`. -/
theorem CyclicNormCharacter.onEnlargedValues_canonical
    (hom : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (hr1 : le one r ∈ theory D x) :
    OnClasses D x (characterValues P (canonicalCharacterModulus P r) F)
      (canonicalCharacterModulus P r)
      (characterReader P (canonicalCharacterModulus P r) F) R :=
  hom.onEnlargedValues ord (OrderProgram.enlarged_multiple (p := P) ord hr1)
    (of_derivation .nil (dvd_of_multiple (.eqRefl _)))

/-- Canonical-modulus cardinality bound `card ≤ R`. -/
theorem CyclicNormCharacter.card_le_canonical
    (hom : CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F)
    (ord : orderData P.E P.e P.d P.D ∈ theory D x)
    (hr1 : le one r ∈ theory D x) :
    le (characterValues P (canonicalCharacterModulus P r) F).card R ∈ theory D x :=
  hom.card_le ord (OrderProgram.enlarged_multiple (p := P) ord hr1)
    (of_derivation .nil (dvd_of_multiple (.eqRefl _)))

/-- Represented quotient on a trace order from a `CyclicNormCharacter`. -/
theorem CyclicNormCharacter.representedQuotient
    {A : TraceOrder 1}
    (h : Supported (theory D x) (fun Γ => IndexData Γ A c))
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A c
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F) :
    let P := traceToOrderProgram A c
    A.representedQuotient c (characterValues P (canonicalCharacterModulus P r) F).card D x :=
  TraceOrder.represented_enlarged_residue h hr1 hom.toNormTag

/-- The cardinality of the cyclic character quotient divides `A.indexOrder c`. -/
theorem CyclicNormCharacter.dvd_indexOrder
    {A : TraceOrder 1}
    (h : Supported (theory D x) (fun Γ => IndexData Γ A c))
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A c
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r R F) :
    let P := traceToOrderProgram A c
    dvd (characterValues P (canonicalCharacterModulus P r) F).card (A.indexOrder c) ∈ theory D x := by
  obtain ⟨_, uses, data⟩ := h.obtain_context
  exact data.represented_dvd uses (hom.representedQuotient h hr1)

/-- `Voronoi.primeZeros` directly from a `SplitFamily` and a `CyclicNormCharacter`
of order `pw p (succ k)`. -/
theorem CyclicNormCharacter.primeZeros
    {A : TraceOrder 1} {G : RowGenerator 1} {M p k : PTm 1} (c₀ : PTm 1)
    (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    (hp : prime p ∈ theory D x) (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p (succ k)) F) :
    let P := traceToOrderProgram A one
    let l := canonicalCharacterModulus P r
    let b := characterValues P l F
    let χ := characterReader P l F
    Voronoi.primeZeros (coefficients A b χ) (canonicalSplitPrime M A) (canonicalSplitQuotient M A)
      M (pw p (succ k)) c₀ (parameters A G M (pw p (succ k))) ∈ theory D x := by
  let P := traceToOrderProgram A one
  let l := canonicalCharacterModulus P r
  have ord := traceToOrderProgram_mem_orderData family.index
  have pres := OrderProgram.enlarged_multiple (p := P) ord hr1
  have hr : dvd r l ∈ theory D x := of_derivation .nil (dvd_of_multiple (.eqRefl _))
  exact (hom.onEnlargedValues ord pres hr).primeZeros c₀ family hM hp rfl rfl rfl rfl pres
    (hom.values_productCongruence ord pres hr)

/-- Prime-power divisibility of `term N e * u` from a `SplitFamily` on `N * pw p (succ k)`
and a `CyclicNormCharacter` of order `pw p (succ k)`, with no manual `PairLabels` or
`graphCovered` arguments. -/
theorem CyclicNormCharacter.dvd_term_mul_succ
    {N e p k : PTm 1} {z u v s b₀ : ZT 1} (r_zb t_zb : ZB)
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x)
    {A : TraceOrder 1} {G : RowGenerator 1}
    (family : SplitFamily D x (N * pw p (succ k)) A G)
    (hr1 : le one r ∈ theory D x)
    (hom : let P := traceToOrderProgram A one
           CyclicNormCharacter D x P.enlarged.E P.enlarged.d r (pw p (succ k)) F)
    (conj : let P := traceToOrderProgram A one
            let l := canonicalCharacterModulus P r
            let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
            conjugates (coefficients A (characterValues P l F) (characterReader P l F))
              r_zb t_zb N (pw p (succ k)) e w_v ∈ theory D x)
    (atOne : let P := traceToOrderProgram A one
             let l := canonicalCharacterModulus P r
             let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
             dvd (pw p (succ k))
               (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val one w_v -
                 ZT.ofNat (imageScale N p e) * s)) ∈ theory D x)
    (atNeg : let P := traceToOrderProgram A one
             let l := canonicalCharacterModulus P r
             let w_v := parameters A G (N * pw p (succ k)) (pw p (succ k))
             dvd (pw p (succ k))
               (zabs ((coefficients A (characterValues P l F) (characterReader P l F)).val
                   (monus (N * pw p (succ k)) one) w_v +
                 (coefficients A (characterValues P l F) (characterReader P l F)).val one w_v))
               ∈ theory D x)
    (gen : dvd (pw p (succ k))
      (zabs (ZT.ofNat (imageScale N p e) * z - b₀ * (ZT.ofNat (imageScale N p e) * s))) ∈ theory D x)
    (prod : step (pw p (succ k)) one z u v ∈ theory D x)
    (odd : dvd (pw p (succ k)) (zabs (v + u)) ∈ theory D x) :
    dvd (pw p (succ k)) (zabs (ZT.ofNat (term N e) * u)) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := hom.primeZeros (multiplier N p) family hM2 hp hr1
  ipra_derive [large, he, hp, hq, hh, hlev, conj, atOne, atNeg, htests, gen, prod, odd]
  exact term_of_generator _ r_zb t_zb _ (succ k) large he hp hq hh hlev conj atOne atNeg htests
    gen prod odd

#print axioms CyclicNormCharacter.toNormTag
#print axioms CyclicNormCharacter.residue_principal_zero
#print axioms CyclicNormCharacter.values_productCongruence
#print axioms CyclicNormCharacter.onEnlargedValues
#print axioms CyclicNormCharacter.card_le
#print axioms CyclicNormCharacter.onEnlargedValues_canonical
#print axioms CyclicNormCharacter.card_le_canonical
#print axioms CyclicNormCharacter.representedQuotient
#print axioms CyclicNormCharacter.dvd_indexOrder
#print axioms CyclicNormCharacter.primeZeros
#print axioms CyclicNormCharacter.dvd_term_mul_succ

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
