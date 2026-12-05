import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.SmallModulusRealAxisMass
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueAxisMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicRadius

/-! A complete-period identity with two nonzero residues suffices
to certify the raw real-axis Dirichlet prefixes. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwoResidueCharacterAxis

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

/-- The literal prefix over one new period contains only the identity
slot and a fixed second character slot. Every arithmetic and sampling
input remains available to the object proof producer. -/
def periodLaw (q r : ℕ) : Prop := ∀ {k : ℕ} {Δ : List (Fm PTm k)}
    (M o c K p a b tp tn den : PTm k), (Δ ⊢[PRAAx] lt o (count (num q))) →
    (Δ ⊢[PRAAx] le one den) → (Δ ⊢[PRAAx] tp ≐ tn) →
    let head (N : PTm k) := shortPrefix N (num q) o c K p a b tp tn den
    let R (u : PTm k) := radiusPoint (rootWeight K a b u) (unit K)
    (Δ ⊢[PRAAx] head (succ M*num q) ≐ qadd (qadd (head (M*num q)) (R (M*num q+one)))
      (qmul (sample (num q) o c (num r)) (R (M*num q+num r))))

variable (q r : ℕ)

def value (M o c K a b : PTm n) :=
  qadd (radiusPoint (mass M K a b (num q) one) (unit K))
    (qmul (sample (num q) o c (num r)) (radiusPoint (mass M K a b (num q) (num r)) (unit K)))

ipra_subst value [GaussianRationalHorner.subst_qadd,GaussianRationalHorner.subst_qmul,subst_radiusPoint,subst_sample,
  subst_mass,subst_unit,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private def law (M o c K p a b tp tn den : PTm n) : Fm PTm n :=
  sum body (M*num q) (prefixData (num q) o c K p a b tp tn den) ≐ value q r M o c K a b

ipra_subst law [subst_sum,subst_prefixData,subst_value,PTm.subst_mul,PTm.subst_num]

private theorem start (o c K p a b tp tn den : PTm n) : Γ ⊢[PRAAx] law q r zero o c K p a b tp tn den := by
  let x := prefixData (num q) o c K p a b tp tn den
  have hD := unit_positive (Γ := Γ) K
  have z : Γ ⊢[PRAAx] radiusPoint zero (unit K) ≐ qzero :=
    canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hD) qzero_canonical hD
      (radius_represents zero _ hD) (zero_represents _)
  have az := (radius_congr (mass_zero (Γ := Γ) K a b (num q) one) (.eqRefl (unit K))).eqTrans z
  have bz := (radius_congr (mass_zero (Γ := Γ) K a b (num q) (num r)) (.eqRefl (unit K))).eqTrans z
  have target := (qadd_congr az ((qmul_congr (.eqRefl (sample (num q) o c (num r))) bz).eqTrans (qmul_zero_right _))).eqTrans
    (qzero_add qzero qzero_canonical)
  exact (sum_index_congr body (zero_mul (num q)) (.eqRefl x)).eqTrans ((GaussianRationalFiniteSum.sum_zero body x).eqTrans target.eqSymm)

private theorem step (M o c K p a b tp tn den : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num q)))
    (hd : Γ ⊢[PRAAx] le one den) (height : Γ ⊢[PRAAx] tp ≐ tn) (period : periodLaw q r) (ih : Γ ⊢[PRAAx] law q r M o c K p a b tp tn den) :
    Γ ⊢[PRAAx] law q r (succ M) o c K p a b tp tn den := by
  let Z := sample (num q) o c (num r)
  let D := unit K
  let A (r : PTm n) := radiusPoint (mass M K a b (num q) r) D
  let B (r : PTm n) := radiusPoint (rootWeight K a b (M*num q+r)) D
  have hD := unit_positive (Γ := Γ) K
  have combine (r : PTm n) : Γ ⊢[PRAAx] qadd (A r) (B r) ≐ radiusPoint (mass (succ M) K a b (num q) r) D :=
    (radius_add_same _ _ _ hD).eqTrans (radius_congr (mass_succ M K a b (num q) r).eqSymm (.eqRefl _))
  have e := period M o c K p a b tp tn den ho hd height
  exact e.eqTrans ((qadd_congr (qadd_congr ih (.eqRefl _)) (.eqRefl _)).eqTrans
    ((shuffle_four (A one) (qmul Z (A (num r))) (B one) (qmul Z (B (num r)))).eqTrans
      (qadd_congr (combine one) ((qmul_add Z _ _).eqSymm.eqTrans (qmul_congr (.eqRefl _) (combine (num r)))))))

theorem prefix_eq (period : periodLaw q r) (M o c K p a b tp tn den : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num q)))
    (hd : Γ ⊢[PRAAx] le one den) (height : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] shortPrefix (M*num q) (num q) o c K p a b tp tn den ≐ value q r M o c K a b := by
  let up (x : PTm n) := Syn.shift x
  have all : Γ ⊢[PRAAx] .all (law q r (var 0) (up o) (up c) (up K) (up p) (up a) (up b) (up tp) (up tn) (up den)) := by
    ipra_qfind [up,subst_law]
    · exact start q r o c K p a b tp tn den
    · have ok : Γ.map Fm.shift ⊢[PRAAx] lt (up o) (count (num q)) := by
        simpa only [up,Syn.shift,subst_count,PTm.subst_num] using Order.shift_lt ho
      exact step q r _ _ _ _ _ _ _ _ _ _ ok.wk (Order.shift_one_le hd).wk height.shift.wk period Prf.hyp0
  change Γ ⊢[PRAAx] law q r M o c K p a b tp tn den
  simpa only [up,subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE M

/-- An eighth-unit floor on the literal rounded prefix. The only
clock requirement pays the second character sample's radial error. -/
theorem prefix_lower (period : periodLaw q r) (hq : Γ ⊢[PRAAx] le one (num q : PTm n))
    (hr : Γ ⊢[PRAAx] le two (num r : PTm n)) (M o c K p a b tp tn den s : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num q)))
    (hb : Γ ⊢[PRAAx] le one b) (half : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (height : Γ ⊢[PRAAx] tp ≐ tn) (hc : Γ ⊢[PRAAx] le (phaseClock s) c)
    (budget : Γ ⊢[PRAAx] le (num 8*succ M+one) (unit s)) :
    Γ ⊢[PRAAx] lower (shortPrefix (succ M*num q) (num q) o c K p a b tp tn den) one (num 8) := by
  have gap := SmallModulusRealAxisMass.quarter_gap M K a b (num q) (num r) hb half hr
  have cap := SmallModulusRealAxisMass.mass_cap (Γ := Γ) (succ M) K a b (num q) (num r)
  have h := RetainedCharacterDyadicRadius.sample_bound (num q) o c (num r) s
    (Common.pos_of_one_le hq) ho hc
  exact lower_congr (prefix_eq q r period (succ M) o c K p a b tp tn den ho hd height).eqSymm (.eqRefl _) (.eqRefl _)
    (TwoResidueAxisMargin.eighth _ _ _ _ _ _ (unit_positive _) gap cap budget h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwoResidueCharacterAxis
