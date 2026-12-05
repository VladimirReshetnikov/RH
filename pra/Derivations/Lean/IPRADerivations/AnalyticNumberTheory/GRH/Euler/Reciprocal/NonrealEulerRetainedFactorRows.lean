import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerLocalFactorPerturbation
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerRealFactorReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedCharacterSquareSamples

/-! The common real-axis samples of the generated character and its
square give the exact local disk template up to a paid dyadic error. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerRetainedFactorRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (qone power powerF bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open ChangedLevelCharacterSamples (sample)
open GeneratedExponentTables (count)
open GeneratedCharacterSquare (squareIndex squareSourceDigit square_index_lookup)
open GeneratedCharacterSquareSamples (square_sample_product)
open RetainedCharacterDyadicRadius (phaseClock sample_bound)
open NonrealEulerCenterPayment (eulerCombination)
open NonrealEulerLocalFactors (factor)
open NonrealEulerUnitNormalization (normalized)
open NonrealEulerLocalFactorPerturbation (localBudget local_near_unit)
open NonrealEulerRealFactorReadback (real_factor_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def principalFactor (K N a b : PTm n) : PTm n :=
  factor (rootWeight K a b N) (unit K) qone

def reference (q o c K N a b s : PTm n) : PTm n :=
  let g := normalized (sample q o c N) one (unit s)
  let T := rootWeight K a b N
  let R := unit K
  eulerCombination (principalFactor K N a b) (factor T R g) (factor T R (qmul g g))

private theorem factor_congr (T : PTm n) {R R' z z' : PTm n}
    (hR : Γ ⊢[PRAAx] R ≐ R') (hz : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] factor T R z ≐ factor T R' z' := by
  unfold factor
  ipra_congr ((GaussianRationalMetric.qsub qone (qmul
    (GaussianRationalHorner.ofGaussian (ComplexLogarithmRemainder.scale (var 0) ComplexLogarithmRemainder.oneCode)
      (var 1)) (var 2))) : PTm 3) with [.eqRefl T,hR,hz]
    using [GaussianRationalMetric.subst_qsub,GaussianRationalReciprocal.subst_qone,
      GaussianRationalHorner.subst_ofGaussian,ComplexLogarithmRemainder.subst_scale,
      ComplexLogarithmRemainder.subst_oneCode]

private theorem combination_congr {p p' q q' r r' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hq : Γ ⊢[PRAAx] q ≐ q') (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] eulerCombination p q r ≐ eulerCombination p' q' r' :=
  qmul_congr (congrAp2 powerF (.eqRefl _) hp) (qmul_congr (congrAp2 powerF (.eqRefl _) hq) hr)

private theorem stage_le (s : PTm n) : Γ ⊢[PRAAx] le (phasePrecisionFloor s) (phaseClock s) :=
  add_le_add_right (num 526) (le_trans (le_add_right s s) (le_add_right (s+s) (num 14)))

/-- The two literal sampled complex factors use the same real-axis weight
as the principal factor, and the combined row is close to the unit disk. -/
theorem real_row_near_unit (q o r c K p N a b den s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] lt r q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q o r))
    (hDen : Γ ⊢[PRAAx] le one den) (hc : Γ ⊢[PRAAx] le (phaseClock s) c) :
    let F := ChangedLevelEulerFactorName.factor q o c K p N a b zero zero den
    let G := ChangedLevelEulerFactorName.factor q (squareIndex q o) c K p N a b zero zero den
    let Z := reference q o c K N a b s
    Γ ⊢[PRAAx] bounded Z one one ⋏
      distanceBounded (eulerCombination (principalFactor K N a b) F G)
        Z (localBudget cyclicProductBudget) (unit s) := by
  let j := squareIndex q o
  let T := rootWeight K a b N
  let D := unit K
  let V := monus D T
  let χ := sample q o c N
  let sq := sample q j c N
  let H := unit s
  let g := normalized χ one H
  have hD := unit_positive (Γ := Γ) K
  have hH := unit_positive (Γ := Γ) s
  have hV : Γ ⊢[PRAAx] D ≐ T+V := eq_add_of_le (rw_le K a b N)
  have hR : Γ ⊢[PRAAx] le one (T+V) := le_congr (.eqRefl _) hV hD
  have hj := (square_index_lookup q o r hq ho hr hw).andE₁
  have qRad := sample_bound q o c N s hq ho hc
  have sRad : Γ ⊢[PRAAx] bounded sq two one :=
    bounded_radius_mono _ _ _ _ _ hH (le_refl one)
      (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left H hH))
      (sample_bound q j c N s hq hj hc)
  have near := distance_symmetric _ _ _ _ hH
    (square_sample_product q o r c N s hq ho hr hw (le_trans (stage_le s) hc))
  have both := local_near_unit T V χ sq cyclicProductBudget H hR hH qRad sRad near
  have refl : Γ ⊢[PRAAx] eulerCombination (factor T (T+V) qone) (factor T (T+V) g)
      (factor T (T+V) (qmul g g)) ≐ reference q o c K N a b s :=
    combination_congr (factor_congr T hV.eqSymm (.eqRefl _))
      (factor_congr T hV.eqSymm (.eqRefl _)) (factor_congr T hV.eqSymm (.eqRefl _))
  have actual := combination_congr (factor_congr T hV.eqSymm (.eqRefl qone))
    ((factor_congr T hV.eqSymm (.eqRefl χ)).eqTrans (real_factor_at q o c K p N a b den hDen).eqSymm)
    ((factor_congr T hV.eqSymm (.eqRefl sq)).eqTrans (real_factor_at q j c K p N a b den hDen).eqSymm)
  exact .andI (bound_congr refl (.eqRefl _) (.eqRefl _) both.andE₁)
    (distance_congr actual refl (.eqRefl _) (.eqRefl _) both.andE₂)

/-- Unfold the actual regular named factors at their shared internal
clock. This is the row form used by the factorial mask product. -/
theorem named_row_near_unit (q o r p N a b den s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] lt r q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q o r))
    (hDen : Γ ⊢[PRAAx] le one den) (hp : Γ ⊢[PRAAx] le (s+s+num 14) p) :
    let u := GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost p
    let K := RawCharacterRealWeightAgreement.rawClock u b
    let c := phasePrecisionFloor u
    let F := ChangedLevelNamedFactorTable.namedSample p q o N a b zero zero den
    let G := ChangedLevelNamedFactorTable.namedSample p q (squareIndex q o) N a b zero zero den
    let Z := reference q o c K N a b s
    Γ ⊢[PRAAx] bounded Z one one ⋏
      distanceBounded (eulerCombination (principalFactor K N a b) F G)
        Z (localBudget cyclicProductBudget) (unit s) := by
  let u := GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost p
  let K := RawCharacterRealWeightAgreement.rawClock u b
  let c := phasePrecisionFloor u
  have hp' : Γ ⊢[PRAAx] le p u := le_add_right _ _
  have hc : Γ ⊢[PRAAx] le (phaseClock s) c := add_le_add_right _ (le_trans hp hp')
  have row := real_row_near_unit q o r c K u N a b den s hq ho hr hw hDen hc
  have oEq := ChangedLevelEulerFactorName.name_at_literal_factor (Γ := Γ) p q o N a b zero zero den
  have jEq := ChangedLevelEulerFactorName.name_at_literal_factor (Γ := Γ) p q (squareIndex q o) N a b zero zero den
  exact .andI row.andE₁ (distance_congr (combination_congr (.eqRefl _) oEq.eqSymm jEq.eqSymm)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) row.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerRetainedFactorRows
