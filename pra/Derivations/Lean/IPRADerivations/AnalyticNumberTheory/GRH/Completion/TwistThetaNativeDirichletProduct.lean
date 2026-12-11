import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeCharacterMultiplication
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightReciprocalProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightDirichletPrefix

/-! The positive-index coefficients of the original right-edge Dirichlet prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeDirichletProduct

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelCharacterSamples (sample)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock sample_bound)
open TwistThetaCandidateReadback (primeCharacter subst_primeCharacter)
open TwistThetaCharacterAmplitudes (characterData rawCharacterBody raw_character_at)
open TwistThetaNativeCharacterMultiplication (native_character_multiplication)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightDirichletPrefix (prefixBody prefixData term term_at subst_coefficient)
open TwistThetaRightReciprocalProduct (reciprocal_power_product)
open TwistThetaRightSuffixComparison (coefficient_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (q o d c a r w B : PTm n) : PTm n :=
  qmul (nativeTwist q o d c a) (coefficient (pred a) r w B)

ipra_subst value [subst_nativeTwist, subst_coefficient]

/-- The native prefix reader addressed by the positive integer itself. -/
def positiveBody : PTm 2 := inst2 (prefixBody rawCharacterBody) (pred (var 0)) (var 1)

theorem positive_at (q o d c a r s w B : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] inst2 positiveBody a (prefixData d (characterData q o c s) r w B) ≐
      value q o d c a r w B := by
  let x := prefixData d (characterData q o c s) r w B
  change Γ ⊢[PRAAx] Syn.subst ![a,x] (inst2 (prefixBody rawCharacterBody) (pred (var 0)) (var 1)) ≐ _
  simp only [subst_inst2, PTm.subst_pred, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have read := term_at (Γ := Γ) rawCharacterBody (pred a) d (characterData q o c s) r w B
  have primeRead : Γ ⊢[PRAAx] primeCharacter d (succ (pred a)) ≐ primeCharacter d a := by
    ipra_congr (primeCharacter (var 0) (var 1)) with [Prf.eqRefl d, ha.eqSymm] using [subst_primeCharacter]
  have coefficientRead := qmul_congr primeRead
    ((raw_character_at q o c s (pred a)).eqTrans (by
      ipra_congr (sample (var 0) (var 1) (var 2) (var 3))
        with [Prf.eqRefl q, Prf.eqRefl o, Prf.eqRefl c, ha.eqSymm] using [ChangedLevelCharacterSamples.subst_sample]))
  exact read.eqTrans (qmul_congr coefficientRead (.eqRefl (coefficient (pred a) r w B)))

private theorem twist_bound (q o d c a r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (late : Γ ⊢[PRAAx] le (phaseClock r) c) :
    Γ ⊢[PRAAx] bounded (nativeTwist q o d c a) two one := by
  have hU := unit_positive (Γ := Γ) r
  have h : Γ ⊢[PRAAx] bounded (sample q o c a) two one :=
    bounded_radius_mono _ _ _ _ _ hU (le_refl one)
      (by ipra_le! with [hU]) (sample_bound q o c a r hq ho late)
  exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product_one (character_unit d a) h)

def productBudget : PTm n := cyclicProductBudget*(num 15*num 15)+two*num 62

ipra_subst productBudget [cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
  CharacterRootPhaseCutoffs.productBudget]

/-- Native character and reciprocal-power errors combine at one common
clock, for every pair of positive indices. -/
theorem value_product (q o d c a b r w B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (late : Γ ⊢[PRAAx] le (phaseClock r) c)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (value q o d c a r w B) (value q o d c b r w B))
      (value q o d c (a*b) r w B) productBudget (unit r) := by
  have phaseLate : Γ ⊢[PRAAx] le (phasePrecisionFloor r) c := by
    ipra_le! with [late] using [phaseClock, phasePrecisionFloor]
  have phase := native_character_multiplication q o d c a b r hq ho hd hodd phaseLate
  have index : Γ ⊢[PRAAx] coefficient
      (pred (succ (pred a)*succ (pred b))) r w B ≐ coefficient (pred (a*b)) r w B := by
    ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3))
      with [congrPred (congrMul ha.eqSymm hb.eqSymm), Prf.eqRefl r, Prf.eqRefl w, Prf.eqRefl B]
      using [subst_coefficient]
  have powers := distance_congr (.eqRefl _) index (.eqRefl _) (.eqRefl _)
    (reciprocal_power_product (pred a) (pred b) r w B hB hw)
  have cap := bounded_product_one (coefficient_bound (pred a) r w B hB hw)
    (coefficient_bound (pred b) r w B hB hw)
  have joined := product_distance _ _ _ _ _ _ _ _ _ (unit_positive r) phase powers cap (twist_bound q o d c (a*b) r hq ho late)
  exact distance_congr (qmul_shuffle (nativeTwist q o d c a) (coefficient (pred a) r w B)
    (nativeTwist q o d c b) (coefficient (pred b) r w B)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) joined

#print axioms positive_at
#print axioms value_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeDirichletProduct
