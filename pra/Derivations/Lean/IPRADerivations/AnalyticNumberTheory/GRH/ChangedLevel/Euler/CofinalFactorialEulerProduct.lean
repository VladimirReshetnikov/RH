import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.FactorialLevelEulerProduct

/-! The factorial Euler identity with freely chosen common clocks.
Multiple characters and ordinates can use the same modulus, source
sample precision and fresh-prime table precision. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CofinalFactorialEulerProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalReciprocal (qone)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric distance_radius_mono)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianNameArithmetic (multiplyModulus product_distance)
open GaussianNameEquivalence (cross_diagonal_at point_at_later)
open GaussianNameBounds (U)
open RawCharacterFractionalLogName (tailIndex nameF data)
open RawCharacterFractionalLogTail (stage)
open ChangedLevelNamedEulerStep (rawF)
open ChangedLevelNamedEulerQuotient (sourceData correctionData productData correctionF productF)
open ChangedLevelCorrectionName (radius budget)
open FactorialLevelEulerProduct (modulus product_near_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (q M o a b u v den R stride : PTm n) :=
  let Q := modulus q M
  let m := quo Q q
  let x := sourceData q o a b u v den R stride
  let f := correctionData q Q o a b u v den
  let y := data q o a b u v den zero
  (multiplyModulus rawF correctionF x f+one)+(two*radius q m+U nameF y*(one+budget q m))

def commonFloor (s M q o a b u v den R stride : PTm n) :=
  s+binaryLength (cost q M o a b u v den R stride)

/-- Both clocks are independent inputs above the printed lower bounds.
All prime factors in all applications use the same rational table clock p. -/
theorem common_product_near_one (s M t p q o a b u v den R stride : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterStridedName.source q o a b u v den R stride)
    (hStrict : Γ ⊢[PRAAx] lt b a) (hM : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M)
    (hT : Γ ⊢[PRAAx] le (commonFloor s M q o a b u v den R stride) t)
    (hp : Γ ⊢[PRAAx] le t p) :
    let Q := modulus q M
    let m := quo Q q
    let table := ChangedLevelNamedFactorTable.table p q m o a b u v den
    Γ ⊢[PRAAx] distanceBounded (qmul (ap2 nameF t (data q o a b u v den zero))
      (GaussianEulerCorrection.correction (q*m) table)) qone (num 7) (unit s) := by
  intro Q m table
  let x := sourceData q o a b u v den R stride
  let f := correctionData q Q o a b u v den
  let y := data q o a b u v den zero
  let z := productData q Q o a b u v den R stride
  let B := budget q m
  let H := cost q M o a b u v den R stride
  let L := GaussianEulerCorrection.correction (q*m) table
  have hF : Γ ⊢[PRAAx] ChangedLevelCorrectionName.source q o b den :=
    .andI hs.andE₁ (.andI hs.andE₂.andE₁ (.andI hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₂.andE₁))
  have hx := RawCharacterStridedName.name_pointCN q o a b u v den R stride hs
  have hf := ChangedLevelCorrectionName.name_pointCN q m o a b u v den hF
  have hy := RawCharacterFractionalLogName.name_pointCN q o a b u v den zero
    (.andI hs.andE₁ (.andI hs.andE₂.andE₁ (.andI hs.andE₂.andE₂.andE₁ (.andI hStrict hs.andE₂.andE₂.andE₂.andE₂.andE₁))))
  have raw := cross_diagonal_at t (RawCharacterFractionalNameAgreement.cross_agreement q o a b u v den R stride hs hStrict)
  have sampled := ChangedLevelCorrectionName.named_to_correction_cross t p q m o a b u v den hF
  have payFactor : Γ ⊢[PRAAx] le ((unit p+B*unit t)*unit t) ((one+B)*(unit t*unit p)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ (le_refl (unit t*unit p))
      (mul_le_mul_left (B*unit t) (GaussianExponentialReference.unit_monotone hp)))
  have factor : Γ ⊢[PRAAx] distanceBounded (ap2 correctionF t f) L (one+B) (unit t) :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive t) (unit_positive p))
      (unit_positive t) payFactor sampled
  have rows := product_distance _ _ _ _ _ _ _ _ _ (unit_positive t) raw factor
    (ChangedLevelCorrectionName.name_bound t q m o a b u v den hF) (GaussianNameBounds.sample_bound nameF y t hy)
  have product := GaussianNameRingLaws.multiply_sample_error rawF correctionF x f t hx hf
  have literal : Γ ⊢[PRAAx] distanceBounded (ap2 productF t z) (qmul (ap2 nameF t y) L) H (unit t) :=
    distance_triangle_same _ _ _ _ _ _ (unit_positive t) product rows
  have pay := le_trans (le_congr (mul_comm _ _) (pw_add two s (binaryLength H)).eqSymm
    (mul_le_mul_left (unit s) (binary_length_correct (Γ := Γ) H).andE₁)) (GaussianExponentialReference.unit_monotone hT)
  have first := distance_radius_mono _ _ H (unit t) one (unit s) (unit_positive t) (unit_positive s)
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay) (distance_symmetric _ _ _ _ (unit_positive t) literal)
  have st : Γ ⊢[PRAAx] le s t := le_trans (le_add_right s (binaryLength H)) hT
  have pt := point_at_later productF z s t (GaussianNameArithmetic.multiply_fast rawF correctionF x f hx hf) st
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive s) first
      (distance_triangle_same _ _ _ _ _ _ (unit_positive s) pt
        (product_near_one s M q o a b u v den R stride hs hStrict hM)))

/-- The literal signed numerator itself is an integral height bound for
a positive ordinate denominator. This fixes the auxiliary raw stride to one. -/
def height (u v : PTm n) := Foundations.GapDecision.zabs (⟨u,v⟩ : ZT n)

theorem strict_product_near_one (s M t p q o a b u v den : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hM : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M)
    (hT : Γ ⊢[PRAAx] le (commonFloor s M q o a b u v den (height u v) one) t)
    (hp : Γ ⊢[PRAAx] le t p) :
    let m := quo (modulus q M) q
    let table := ChangedLevelNamedFactorTable.table p q m o a b u v den
    Γ ⊢[PRAAx] distanceBounded (qmul (ap2 nameF t (data q o a b u v den zero))
      (GaussianEulerCorrection.correction (q*m) table)) qone (num 7) (unit s) := by
  have ha := h.andE₂.andE₂.andE₂.andE₁
  have hd := h.andE₂.andE₂.andE₂.andE₂
  have twopos : Γ ⊢[PRAAx] le one (two*one) := le_congr (one_mul one) (.eqRefl _)
    (mul_le_mul_right one Common.one_le_two)
  have step := le_trans (le_of_lt ha) (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a twopos))
  have bound := ComplexPhaseVariation.coefficient_bound u v den (height u v) hd
    (le_congr ((mul_comm (height u v) one).eqTrans (one_mul (height u v))) (.eqRefl _) (mul_le_mul_left (height u v) hd))
  exact common_product_near_one s M t p q o a b u v den (height u v) one
    (.andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁
      (.andI step (.andI hd (.andI bound (le_refl one))))))) ha hM hT hp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CofinalFactorialEulerProduct
