import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeIdentificationSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeNameQuotient

/-! Multiplying the original normalized Jacobi point name by its
native gauge gives the named holomorphic chart value. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeIdentification

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyF multiplyData multiply_at multiply_fast multiplyModulus product_distance)
open GaussianNameBounds (U subst_U sample_bound)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (equivalent_of_envelope)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul qmul_canonical canonical_unique)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binary_length_correct)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiClockOrder (normalized_ready_mono)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiGaugeIdentificationSchedule (Schedule schedule paid comparisonClock)
open TerminalVacuumJacobiGaugeNameQuotient (value_against_name)
open TerminalVacuumJacobiGaugeNormalized (gaugeCap gauge_bound value_comparison)
open TerminalVacuumJacobiGaugeWindow (rowBudget)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiOriginApartUniform (cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productF : PR 2 :=
  multiplyF TerminalVacuumJacobiGaugeName.nameF TerminalVacuumJacobiPointName.nameF

def productData (N d H : PTm n) (a b : ZT n) :=
  multiplyData TerminalVacuumJacobiGaugeName.nameF TerminalVacuumJacobiPointName.nameF
    (TerminalVacuumJacobiGaugeName.nameData N d H a b) (TerminalVacuumJacobiPointName.data N d a b)

def budget (N d H : PTm n) (a b : ZT n) :=
  TerminalVacuumJacobiGaugeName.budget d H*(U TerminalVacuumJacobiPointName.nameF (TerminalVacuumJacobiPointName.data N d a b))+
    gaugeCap+two

ipra_subst productData [GaussianNameArithmetic.subst_multiplyData,TerminalVacuumJacobiGaugeName.subst_nameData,
  TerminalVacuumJacobiPointName.subst_data]
ipra_subst budget [TerminalVacuumJacobiGaugeName.subst_budget,TerminalVacuumJacobiPointName.subst_data,gaugeCap,pw]

private theorem original_against_common (S : Schedule n) (N d E j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hE : Γ ⊢[PRAAx] le one E)
    (hj : Γ ⊢[PRAAx] le E (unit j))
    (orig : Γ ⊢[PRAAx] TerminalVacuumJacobiNormalizedCofinal.ready S.phase S.radial S.phase S.radial
      S.coefficient N d S.cutoff S.originIndex E) :
    Γ ⊢[PRAAx] distanceBounded (ap2 TerminalVacuumJacobiPointName.nameF j (TerminalVacuumJacobiPointName.data N d a b))
      (TerminalVacuumJacobiNormalizedLaw.value S.phase S.radial S.phase S.radial N (numerator d S.coefficient)
        (denominator S.coefficient) S.cutoff S.originIndex a b) one E := by
  let F := unit j
  let p := TerminalVacuumJacobiScheduled.phase N d F
  let q := TerminalVacuumJacobiScheduled.gaussian N d F
  let L := TerminalVacuumJacobiScheduled.tail d F
  let r := TerminalVacuumJacobiScheduled.coefficient N d F
  have earlier := normalized_ready_mono p q p q r N d (succ L) L E F hj
    (TerminalVacuumJacobiScheduled.paid N d F)
  have compared := TerminalVacuumJacobiNormalizedCofinal.cofinal p S.phase q S.radial p S.phase q S.radial
    r S.coefficient N d (succ L) S.cutoff L S.originIndex E zero a b hN hd hE earlier orig
  exact distance_congr (TerminalVacuumJacobiPointName.name_at j N d a b).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) compared

private theorem comparison (S : Schedule n) (N d H j k : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hk : Γ ⊢[PRAAx] le j k)
    (guards : Γ ⊢[PRAAx]
      TerminalVacuumJacobiNormalizedCofinal.ready S.phase S.radial S.phase S.radial S.coefficient N d
        S.cutoff S.originIndex (unit j) ⋏
      TerminalVacuumJacobiNormalizedGaugeCofinal.ready S.phase S.radial S.phase S.radial S.coefficient N d H
        S.cutoff S.originIndex (unit j) ⋏
      le (phasePrecisionFloor (comparisonClock d S.cutoff (unit j))) S.phase ⋏ le (comparisonClock d S.cutoff (unit j)) S.radial ⋏
      le (phasePrecisionFloor j) S.phase ⋏ le j S.radial ⋏ le j S.coefficient) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (ap2 TerminalVacuumJacobiGaugeName.nameF k (TerminalVacuumJacobiGaugeName.nameData N d H a b))
        (ap2 TerminalVacuumJacobiPointName.nameF k (TerminalVacuumJacobiPointName.data N d a b)))
      (ap2 TerminalVacuumJacobiGaugeValueName.nameF j (TerminalVacuumJacobiGaugeValueName.data N d H a b))
      (budget N d H a b) (unit j) := by
  let E := unit j
  let p := S.phase
  let q := S.radial
  let r := S.coefficient
  let K := S.cutoff
  let L := S.originIndex
  let t := comparisonClock d K E
  let C := TerminalVacuumJacobiGaugeName.budget d H
  let X := TerminalVacuumJacobiPointName.data N d a b
  let M := U TerminalVacuumJacobiPointName.nameF X
  let G := TerminalVacuumJacobiGaugeSamples.gauge p q N (numerator d r) (denominator r) H a b
  have hE := unit_positive (Γ := Γ) j
  ipra_obtain ⟨orig,chart,hcmpP,hcmpQ,hp,hq,hr⟩ := guards
  have old := original_against_common S N d E k a b hN hd hE (GaussianExponentialReference.unit_monotone hk) orig
  have gauge := TerminalVacuumJacobiGaugeName.against_name p q r N d H j k a b hN hd hr hq hp hk
  have normOld := sample_bound TerminalVacuumJacobiPointName.nameF X k (TerminalVacuumJacobiPointName.point_name N d a b hN hd)
  have normGauge := gauge_bound p q N (numerator d r) (denominator r) H a b hN (coefficient_range d r hd).andE₁
  have product := product_distance _ G _ _ C one E M gaugeCap hE
    (distance_symmetric _ _ _ _ hE gauge) old normOld normGauge
  have raw := value_comparison p q p q N d r H K L t a b hN hd hcmpP hcmpQ orig.andE₂.andE₂.andE₁ orig.andE₂.andE₂.andE₂
  have paid := (binary_length_correct (Γ := Γ) (cap d*(K*rowBudget)*E)).andE₁
  have middle := distance_radius_mono _ _ _ _ _ _ (unit_positive t) hE
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) raw
  have named := value_against_name p q p q N d r H K L E j a b hN hd hE (le_refl E) chart
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold budget C M X; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ E hE (distance_triangle_same _ _ _ _ _ E hE product middle) named)

/-- A same-index diagonal comparison uses one computed original
window and no external compatibility premise. -/
theorem diagonal (N d H j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded (ap2 productF j (productData N d H a b))
      (ap2 TerminalVacuumJacobiGaugeValueName.nameF j (TerminalVacuumJacobiGaugeValueName.data N d H a b))
      (budget N d H a b) (unit j) := by
  let f := TerminalVacuumJacobiGaugeName.nameF
  let g := TerminalVacuumJacobiPointName.nameF
  let x := TerminalVacuumJacobiGaugeName.nameData N d H a b
  let y := TerminalVacuumJacobiPointName.data N d a b
  let k := exponent (multiplyModulus f g x y) j
  let z := qmul (ap2 f k x) (ap2 g k y)
  have recode : Γ ⊢[PRAAx] GaussianFastValueCut.recode z ≐ z :=
    canonical_unique _ _ _ _ (GaussianFastValueCut.recode_canonical z) (qmul_canonical _ _)
      (GaussianRationalL1.raw_den_positive z) (GaussianFastValueCut.recode_represents z) (GaussianRationalL1.raw_represents z)
  have read := (multiply_at f g x y j).eqTrans recode
  have guards := paid (Γ := Γ) N d H (unit j) j
  generalize schedule N d H (unit j) j = S at guards
  have comp := comparison S N d H j k a b hN hd (le_add_right _ _) guards
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) comp

/-- The named holomorphic chart value is exactly the native product
of the original normalized Jacobi name and the literal gauge. -/
theorem named_equivalence (N d H : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent productF TerminalVacuumJacobiGaugeValueName.nameF
      (productData N d H a b) (TerminalVacuumJacobiGaugeValueName.data N d H a b) := by
  have regular := multiply_fast _ _ _ _ (TerminalVacuumJacobiGaugeName.point_name N d H a b hN hd)
    (TerminalVacuumJacobiPointName.point_name N d a b hN hd)
  refine equivalent_of_envelope _ _ _ _ (budget N d H a b) regular
    (TerminalVacuumJacobiGaugeValueName.point_name N d H a b hN hd) ?_
  unfold rawDiagonal
  ipra_enter with [hN,hd]
    using [subst_budget,subst_productData,TerminalVacuumJacobiGaugeValueName.subst_data]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  exact diagonal (sh N) (sh d) (sh H) j (w a) (w b) hN hd

#print axioms diagonal
#print axioms named_equivalence

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeIdentification
