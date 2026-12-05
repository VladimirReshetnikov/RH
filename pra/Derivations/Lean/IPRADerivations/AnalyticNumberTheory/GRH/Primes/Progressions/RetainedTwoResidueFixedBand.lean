import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueCharacterName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedNearRealAxisReport
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedLowOrdinateCoordinates

/-! On every column from one half to four, the width of the
two-residue near-real band depends only on the modulus. Use the
height-zero Taylor chart to move off the real axis and compare the
original chart to it through their common raw Dirichlet name. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTwoResidueFixedBand

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianRationalLowerBounds (lower lower_congr)
open RetainedTaylorEvaluationName (scheduled clock)
open PrincipalPoleOrdinateFloor (height)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedNearRealAxisReport (width)
open RetainedLowOrdinateCoordinates (localRow row_bounds vertex_recenter)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private def raw (s q o S h i j : PTm n) :=
  ap2 RawCharacterGrowingWeightName.nameF s (RawCharacterGrowingWeightName.data q o i S j (S*h) S h)

/-- The same raw sample mediates between the original and fixed
charts. Both stored stages are allowed to use the prescribed clock. -/
private theorem against_raw (q o J k s S h i j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hk : Γ ⊢[PRAAx] le (clock s) k) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (row : Γ ⊢[PRAAx] le j (two*(S*h))) (chart : Γ ⊢[PRAAx] le h (J+num 8)) :
    Γ ⊢[PRAAx] distanceBounded (scheduled q o J k (centeredVertex J S h i j)) (raw s q o S h i j) (one+two) (unit s) := by
  let z := centeredVertex J S h i j
  let x := RetainedTaylorEvaluationName.data q o J z
  let y := RawCharacterGrowingWeightName.data q o i S j (S*h) S h
  let A := ap2 RetainedTaylorEvaluationName.nameF s x
  have ag := RetainedReportVertexAgreement.cross_agreement_at_vertex q o J S h i j hq ho hS half hr row chart
  have cross := GaussianNameEquivalence.cross_at RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF x y s s ag
  have hu := unit_positive (Γ := Γ) s
  have near : Γ ⊢[PRAAx] distanceBounded A (raw s q o S h i j) two (unit s) :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hu hu) hu (le_of_eq_add (d := zero) (by ipra_ring)) cross
  have hl : Γ ⊢[PRAAx] le S (num 32*i) := by ipra_le sl half + 30*sl (zero_le i)
  have src := RetainedCenterVertexCollar.vertex_source q o J S h i j hq ho hS hl hr row chart
  have stage := distance_congr (.eqRefl _) (RetainedTaylorEvaluationName.sample_at s q o J z).eqSymm
    (.eqRefl _) (.eqRefl _) (RetainedTaylorEvaluationName.later_observation s k q o J z src hk)
  exact distance_triangle_same _ A _ one two (unit s) hu stage near

/-- Transfer any 1/B floor in the fixed real chart to the original
signed grid, losing two factors of two for local variation and chart comparison. -/
theorem stored_of_axis (Q o J k S H i j s B : PTm n) (hq : Γ ⊢[PRAAx] le one Q)
    (ho : Γ ⊢[PRAAx] lt o (count Q)) (hk : Γ ⊢[PRAAx] le (clock s) k)
    (hS : Γ ⊢[PRAAx] le one S) (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S))
    (hB : Γ ⊢[PRAAx] le one B)
    (budget : Γ ⊢[PRAAx] le (((one+two)+(one+two))*(two*(two*B))) ((one*one)*unit s))
    (band : Γ ⊢[PRAAx] le (RetainedNearRealAxisReport.scaledWidth Q zero B*height j (S*H)) S)
    (axis : Γ ⊢[PRAAx] lower (scheduled Q o zero k (centeredVertex zero S (num 8) i (S*num 8))) one B) :
    Γ ⊢[PRAAx] lower (scheduled Q o J k (centeredVertex J S H i j)) one (two*(two*B)) := by
  let h : PTm n := num 8
  let W := RetainedNearRealAxisReport.scaledWidth Q zero B
  let d := height j (S*H)
  let m := localRow S H h j
  have hW : Γ ⊢[PRAAx] le one W :=
    positive_product _ _ (positive_product two B Common.one_le_two hB) (le_add_right _ _)
  have delta : Γ ⊢[PRAAx] le d (S*h) :=
    le_trans (le_trans (le_congr (one_mul d) (.eqRefl _) (mul_le_mul_right d hW)) band)
      (le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S (Common.one_le_succ (num 7))))
  have lo := le_trans (Common.le_add_monus (S*H) j) (add_le_add_left j (le_trans (le_add_left _ _) delta))
  have hi := le_trans (Common.le_add_monus j (S*H)) (add_le_add_left (S*H) (le_trans (le_add_right _ _) delta))
  have rows := row_bounds S H h j lo hi
  have same : Γ ⊢[PRAAx] height j (S*H) ≐ height m (S*h) :=
    Foundations.GapDecision.zabs_congr (ZT.toZ_eq (show Γ ⊢[PRAAx] ZT.eq (⟨j,S*H⟩ : ZT n) (⟨m,S*h⟩ : ZT n) from rows.andE₁))
  have band' := le_congr (congrMul (.eqRefl W) same) (.eqRefl _) band
  have hl : Γ ⊢[PRAAx] le S (num 32*i) := by ipra_le sl half + 30*sl (zero_le i)
  have localFloor := RetainedNearRealAxisReport.stored_scaled Q o zero S h i m k B hB hq ho hS hl right rows.andE₂
    (le_add_left h zero) band' axis
  let X := scheduled Q o zero k (centeredVertex zero S h i m)
  let Y := scheduled Q o J k (centeredVertex J S h i m)
  let mid := raw s Q o S h i m
  have hu := unit_positive (Γ := Γ) s
  have ax := against_raw Q o zero k s S h i m hq ho hk hS half right rows.andE₂ (le_add_left h zero)
  have bx := against_raw Q o J k s S h i m hq ho hk hS half right rows.andE₂ (le_add_left h J)
  have pass := distance_triangle_same X mid Y (one+two) (one+two) (unit s) hu ax (distance_symmetric _ _ _ _ hu bx)
  have twice := positive_product (Γ := Γ) two B Common.one_le_two hB
  have hd := positive_product (Γ := Γ) two (two*B) Common.one_le_two twice
  have endFloor := lower_after_relative_error X Y one (two*B) one twice (le_refl one)
    localFloor (distance_radius_mono X Y _ _ _ _ hu hd budget pass)
  have eq : Γ ⊢[PRAAx] scheduled Q o J k (centeredVertex J S H i j) ≐ Y := by
    ipra_congr (scheduled (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl Q,.eqRefl o,.eqRefl J,.eqRefl k,vertex_recenter J S H h i j m hS rows.andE₁]
      using [RetainedTaylorEvaluationName.subst_scheduled]
  exact lower_congr eq.eqSymm (.eqRefl _) (.eqRefl _) endFloor

/-- The modulus-only band gives a 1/128 floor on the original
Taylor query at every prescribed stage paying ten fixed bits. -/
theorem stored (q r : ℕ) (period : TwoResidueCharacterAxis.periodLaw q r)
    (hq : Γ ⊢[PRAAx] le one (num q : PTm n)) (hr : Γ ⊢[PRAAx] le two (num r : PTm n))
    (o J k S H i j : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num q))) (hk : Γ ⊢[PRAAx] le (clock (num 10)) k)
    (hS : Γ ⊢[PRAAx] le one S) (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S))
    (band : Γ ⊢[PRAAx] le (width (num q) zero*height j (S*H)) S) :
    Γ ⊢[PRAAx] lower (scheduled (num q) o J k (centeredVertex J S H i j)) one (num 128) := by
  let Q : PTm n := num q
  have axis := TwoResidueCharacterName.stored_lower q r period hq hr o zero S (num 8) i (S*num 8) k ho hS half right
    (.eqRefl _) (le_add_left _ _) (le_trans (le_of_eq_add (d := two) (by dsimp only [clock]; ipra_ring)) hk)
  have budget : Γ ⊢[PRAAx] le (((one+two)+(one+two))*(two*(two*num 32)) : PTm n) ((one*one)*unit (num 10)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl (one*one)) (pw_numeral 2 10)).eqSymm
      (le_of_eq_add (d := num 256) (by ipra_ring))
  have result := stored_of_axis Q o J k S H i j (num 10) (num 32) hq ho hk hS half right (Common.one_le_succ (num 31)) budget
    (le_congr (congrMul (RetainedNearRealAxisReport.scaled_at_32 Q zero).eqSymm (.eqRefl _)) (.eqRefl _) band) axis
  exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTwoResidueFixedBand
