import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.ThreeRealCharacterPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.SmallModulusRealAxisMass
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueAxisMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicRadius

/-! The original character prefix modulo three at a complete period
cutoff has a uniform nonzero margin for every σ ≥ 1/2 on the real
axis. All phase clocks are admitted. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ThreeRealCharacterAxis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qzero ofGaussian_canonical canonical_unique zero_represents)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right qzero_canonical qzero_add)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_congr subst_radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr)
open GaussianRationalSumAlgebra (shuffle_four)
open GaussianRationalCoefficientScaling (qmul_add)
open GeneratedExponentTables (count subst_count)
open ChangedLevelCharacterSamples (sample subst_sample)
open ChangedLevelPrimePrefix (prefixData subst_prefixData)
open CorrectedCharacterWeightedTail (body)
open SmallModulusRealAxisMass (mass mass_zero mass_succ subst_mass)
open RawCharacterPrunedSampling (shortPrefix)
open GaussianRationalLowerBounds (lower lower_congr)
open RetainedCharacterDyadicRadius (phaseClock sample_bound)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (M o c K a b : PTm n) :=
  qadd (radiusPoint (mass M K a b (num 3) one) (unit K))
    (qmul (sample (num 3) o c two) (radiusPoint (mass M K a b (num 3) two) (unit K)))

ipra_subst value [GaussianRationalHorner.subst_qadd,GaussianRationalHorner.subst_qmul,subst_radiusPoint,subst_sample,
  subst_mass,subst_unit,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private def law (M o c K p a b tp tn den : PTm n) : Fm PTm n :=
  sum body (M*num 3) (prefixData (num 3) o c K p a b tp tn den) ≐ value M o c K a b

ipra_subst law [subst_sum,subst_prefixData,subst_value,PTm.subst_mul,PTm.subst_num]

private theorem start (o c K p a b tp tn den : PTm n) : Γ ⊢[PRAAx] law zero o c K p a b tp tn den := by
  let x := prefixData (num 3) o c K p a b tp tn den
  have hD := unit_positive (Γ := Γ) K
  have z : Γ ⊢[PRAAx] radiusPoint zero (unit K) ≐ qzero :=
    canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hD) qzero_canonical hD
      (radius_represents zero _ hD) (zero_represents _)
  have az := (radius_congr (mass_zero (Γ := Γ) K a b (num 3) one) (.eqRefl (unit K))).eqTrans z
  have bz := (radius_congr (mass_zero (Γ := Γ) K a b (num 3) two) (.eqRefl (unit K))).eqTrans z
  have target := (qadd_congr az ((qmul_congr (.eqRefl (sample (num 3) o c two)) bz).eqTrans (qmul_zero_right _))).eqTrans
    (qzero_add qzero qzero_canonical)
  exact (sum_index_congr body (zero_mul (num 3)) (.eqRefl x)).eqTrans ((GaussianRationalFiniteSum.sum_zero body x).eqTrans target.eqSymm)

private theorem step (M o c K p a b tp tn den : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num 3)))
    (hd : Γ ⊢[PRAAx] le one den) (height : Γ ⊢[PRAAx] tp ≐ tn) (ih : Γ ⊢[PRAAx] law M o c K p a b tp tn den) :
    Γ ⊢[PRAAx] law (succ M) o c K p a b tp tn den := by
  let Z := sample (num 3) o c two
  let D := unit K
  let A (r : PTm n) := radiusPoint (mass M K a b (num 3) r) D
  let B (r : PTm n) := radiusPoint (rootWeight K a b (M*num 3+r)) D
  have hD := unit_positive (Γ := Γ) K
  have combine (r : PTm n) : Γ ⊢[PRAAx] qadd (A r) (B r) ≐ radiusPoint (mass (succ M) K a b (num 3) r) D :=
    (radius_add_same _ _ _ hD).eqTrans (radius_congr (mass_succ M K a b (num 3) r).eqSymm (.eqRefl _))
  have e := ThreeRealCharacterPeriod.block_step M o c K p a b tp tn den ho hd height
  exact e.eqTrans ((qadd_congr (qadd_congr ih (.eqRefl _)) (.eqRefl _)).eqTrans
    ((shuffle_four (A one) (qmul Z (A two)) (B one) (qmul Z (B two))).eqTrans
      (qadd_congr (combine one) ((qmul_add Z _ _).eqSymm.eqTrans (qmul_congr (.eqRefl _) (combine two))))))

theorem prefix_eq (M o c K p a b tp tn den : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num 3)))
    (hd : Γ ⊢[PRAAx] le one den) (height : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] shortPrefix (M*num 3) (num 3) o c K p a b tp tn den ≐ value M o c K a b := by
  let up (x : PTm n) := Syn.shift x
  have all : Γ ⊢[PRAAx] .all (law (var 0) (up o) (up c) (up K) (up p) (up a) (up b) (up tp) (up tn) (up den)) := by
    ipra_qfind [up,subst_law]
    · exact start o c K p a b tp tn den
    · have ok : Γ.map Fm.shift ⊢[PRAAx] lt (up o) (count (num 3)) := by
        simpa only [up,Syn.shift,subst_count,PTm.subst_num] using Order.shift_lt ho
      exact step _ _ _ _ _ _ _ _ _ _ ok.wk (Order.shift_one_le hd).wk height.shift.wk Prf.hyp0
  change Γ ⊢[PRAAx] law M o c K p a b tp tn den
  simpa only [up,subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE M

/-- An eighth-unit floor on the literal rounded prefix. The only
clock requirement pays the second character sample's radial error. -/
theorem prefix_lower (M o c K p a b tp tn den s : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num 3)))
    (hb : Γ ⊢[PRAAx] le one b) (half : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (height : Γ ⊢[PRAAx] tp ≐ tn) (hc : Γ ⊢[PRAAx] le (phaseClock s) c)
    (budget : Γ ⊢[PRAAx] le (num 8*succ M+one) (unit s)) :
    Γ ⊢[PRAAx] lower (shortPrefix (succ M*num 3) (num 3) o c K p a b tp tn den) one (num 8) := by
  have gap := SmallModulusRealAxisMass.quarter_gap M K a b (num 3) two hb half (le_refl _)
  have cap := SmallModulusRealAxisMass.mass_cap (Γ := Γ) (succ M) K a b (num 3) two
  have h := RetainedCharacterDyadicRadius.sample_bound (num 3) o c two s
    (Common.pos_of_one_le (Common.one_le_succ two)) ho hc
  exact lower_congr (prefix_eq (succ M) o c K p a b tp tn den ho hd height).eqSymm (.eqRefl _) (.eqRefl _)
    (TwoResidueAxisMargin.eighth _ _ _ _ _ _ (unit_positive _) gap cap budget h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ThreeRealCharacterAxis
