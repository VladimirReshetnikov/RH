import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightEdgeTail
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelTaylorPrimeVertex
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexNormSamples
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-! # A fixed margin at the original retained right edge -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightEdgeMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalReciprocal (qone)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values values_succ)
open QuadraticRightBoxGrid (centeredVertex)
open ChangedLevelTaylorPrimeVertex (taylor_source_at_vertex)

export GaussianRationalWeightedApartness (lower_of_near_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def head (s q ordinal S H i j : PTm n) : PTm n :=
  let t := num 16*RawCharacterStridedName.stage s q H (num 16)
  let p := RawCharacterPrecision.cutoffClock q t
  let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q p
  let K := RawCharacterWeightPrecision.weightClock q t
  ChangedLevelPrimeFactor.primeSample q ordinal c K p one i S j (S*H) S

def value (q ordinal J k S H j : PTm n) :=
  entry (values q J k (centeredVertex J S H (num 4*S) j)) (succ ordinal)

/-- Read the original stored Taylor value against an independently later
raw observation at the same report vertex. -/
theorem stored_against_raw (r s q ordinal J k S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le S (num 32*i))
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hrs : Γ ⊢[PRAAx] le r s)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k) :
    Γ ⊢[PRAAx] distanceBounded (entry (values q J k (centeredVertex J S H i j)) (succ ordinal))
      (ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data q ordinal i S j (S*H) S H (num 16)))
      (num 3) (unit r) := by
  let z := centeredVertex J S H i j
  have hx := taylor_source_at_vertex q ordinal J S H i j hq ho hS hleft hright hj hJ
  have cross := RetainedFullReportEvaluatorAgreement.cross_agreement_at_vertex
    q ordinal J S H i j hq ho hS hleft hright hj hJ
  have error := RetainedFullReportEvaluatorAgreement.scheduled_against_raw r s q ordinal J k z _ hx cross hrs hk
  have reading := (RetainedTaylorEvaluationName.scheduled_at q ordinal J k z).eqTrans
    (values_succ q J k z ordinal ho).eqSymm
  exact distance_congr reading (.eqRefl _) (.eqRefl _) (.eqRefl _) error

/-- Lift a raw distance bound against its literal first term to a three-quarters
margin from one for the stored Taylor value at any report vertex. -/
theorem stored_near_unit_of_raw (r q ordinal J k S H i j A B D aNum bNum : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le S (num 32*i))
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k)
    (hraw_first :
      let s := r+num 26
      let t := num 16*RawCharacterStridedName.stage s q H (num 16)
      let p := RawCharacterPrecision.cutoffClock q t
      let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q p
      let K := RawCharacterWeightPrecision.weightClock q t
      Γ ⊢[PRAAx] distanceBounded
        (ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data q ordinal i S j (S*H) S H (num 16)))
        (ChangedLevelPrimeFactor.primeSample q ordinal c K p one i S j (S*H) S) A B)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] le (num 3*D) (aNum*unit r))
    (hb : Γ ⊢[PRAAx] le (A*D) (bNum*B))
    (hsum : Γ ⊢[PRAAx] le (num 4*(aNum+bNum)) (num 3*D)) :
    Γ ⊢[PRAAx] distanceBounded (entry (values q J k (centeredVertex J S H i j)) (succ ordinal)) qone (num 3) (num 4) := by
  let s := r+num 26
  let V := ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data q ordinal i S j (S*H) S H (num 16))
  let z := entry (values q J k (centeredVertex J S H i j)) (succ ordinal)
  have hh : Γ ⊢[PRAAx] head s q ordinal S H i j ≐ qone :=
    ChangedLevelPrimeIdentity.prime_sample_one q ordinal _ _ _ i S j (S*H) S (Common.pos_of_one_le hq) ho
  have raw : Γ ⊢[PRAAx] distanceBounded V qone A B :=
    distance_congr (.eqRefl _) hh (.eqRefl _) (.eqRefl _) hraw_first
  have near := stored_against_raw r s q ordinal J k S H i j hq ho hS hleft hright hj hJ
    (le_add_right r (num 26)) hk
  have a := distance_radius_mono z V (num 3) (unit r) aNum D (unit_positive r) hD ha near
  have b := distance_radius_mono V qone A B bNum D hB hD hb raw
  exact distance_radius_mono z qone (aNum+bNum) D (num 3) (num 4) hD
    (Common.one_le_succ (num 3)) (le_congr (by ipra_ring) (.eqRefl _) hsum)
    (distance_triangle_same z V qone _ _ _ hD a b)

/-- The literal stored Taylor value is within three quarters of one
at every sufficiently late stage of the right-edge evaluation. -/
theorem stored_near_unit (r q ordinal J k S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hr : Γ ⊢[PRAAx] le (num 7) r)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k) :
    Γ ⊢[PRAAx] distanceBounded (value q ordinal J k S H j) qone (num 3) (num 4) := by
  let i := num 4*S
  let s := r+num 26
  have hleft : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_of_eq_add (d := num 127*S) (by dsimp only [i]; ipra_ring)
  have hraw : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal i S j (S*H) S H (num 16) :=
    .andI hq (.andI ho (.andI hS (.andI (le_congr (.eqRefl _) (by ipra_ring) hleft) (.andI hS
      (.andI (RetainedWideVertexAgreement.vertex_ordinate_bound S H j hS hj) (Common.one_le_succ (num 15)))))))
  have pay : Γ ⊢[PRAAx] le (num 96) (unit r) :=
    le_trans (le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] num 96+num 32 ≐ num 128).eqTrans
      (pw_numeral 2 7).eqSymm) (le_add_right (num 96) (num 32))) (GaussianExponentialReference.unit_monotone hr)
  exact stored_near_unit_of_raw r q ordinal J k S H i j (num 17) (num 24) (num 96) (num 3) (num 68)
    hq ho hS hleft (le_refl _) hj hJ hk
    (RawCharacterRightEdgeTail.named_against_first s q ordinal i S j (S*H) S H (num 16)
      hraw (le_refl _) (le_add_left (num 26) r))
    (Common.one_le_succ (num 95)) (Common.one_le_succ (num 23))
    (mul_le_mul_left (num 3) pay) (le_of_eq_add (d := zero) (by ipra_ring))
    (le_of_eq_add (d := num 4) (by ipra_ring))

/-- The original stored nonprincipal Taylor value has norm at least one
quarter at each right-edge vertex with the stated report height. -/
theorem stored_lower (r q ordinal J k S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hr : Γ ⊢[PRAAx] le (num 7) r)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k) :
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower (value q ordinal J k S H j) one (num 4) := by
  exact lower_of_near_unit _ (stored_near_unit r q ordinal J k S H j hq ho hS hj hJ hr hk)

theorem stored_lower_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    ((le one (var 1) ⋏ lt (var 2) (count (var 1)) ⋏ le one (var 5) ⋏
      le (var 7) (two*(var 5*var 6)) ⋏ le (var 6) (var 3+num 8) ⋏ le (num 7) (var 0) ⋏
      le (RetainedTaylorEvaluationName.clock (var 0)) (var 4)) ⟶
    GaussianRationalLowerBounds.lower (value (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)) one (num 4)) :=
  closeUniv 8 (.impI (stored_lower _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightEdgeMargin
