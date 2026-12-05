import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalMobiusCutoffInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalWeightedDyadicRows
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianDyadicHyperbolaTail
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianDirichletInverseLower
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawPoleSample

/-! The finite Euler reciprocal gives an explicit lower bound on the literal
principal Dirichlet head, uniformly in height at every rational Re(s)≥1+1/R.
The positive and negative Möbius rectangle errors are each at most 1/16. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerHeadFloor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody)
open PrincipalSampledReciprocal (row data)
open PrincipalWeightedDyadicRows (factor bounds raw_prefix)
open PrincipalTaylorCommonRowError (rawHead)
open RawCharacterDyadicRate (gap)
open RetainedMobiusCutoffInverse (rootClock)
open GaussianCoefficientNameBounds (unit)
open GaussianDyadicPrefixBounds (cap capLinear cap_linear_le any_pair_linear)
open GaussianDyadicHyperbolaTail (threshold rectangular_at_hyperbola)
open GaussianRationalFiniteSum (sum sum_zero)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianMobiusCutoffInverse (hyperbola)
open GaussianDirichletInverseLower (signed_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Denominator of the head floor. At rate two it is 288. -/
def denominator (rate : PTm n) : PTm n := num 4*(num 4*cap two rate)

/-- The same head floor with a linear budget for the two inverse prefixes. -/
def denominatorLinear (rate : PTm n) := num 4*(num 4*capLinear two rate)

/-- At a single computed sampler clock, all modulus, height, sign-splitting,
and Euler-product errors have been discharged inside iPRA. -/
theorem head_floor_linear (q X floor p a b u v den rate : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hX : Γ ⊢[PRAAx] le one X)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den) (hr : Γ ⊢[PRAAx] le one rate)
    (hg : Γ ⊢[PRAAx] gap rate a b) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (prec : Γ ⊢[PRAAx] le (PrincipalMobiusCutoffInverse.precision X (num 8)) p)
    (span : Γ ⊢[PRAAx] le (threshold rate two two) X) :
    let K := rootClock X floor p a b u v den
    Γ ⊢[PRAAx] lower (rawHead X q K p a b u v den) one (denominatorLinear rate) := by
  let K := rootClock X floor p a b u v den
  let x := data q K p a b u v den
  let y := pairT (succ X) x
  let val (s : Option Bool) := sum (shiftBody (factor s)) X y
  let H := hyperbola true row x (succ X) X
  let J := hyperbola false row x (succ X) X
  let C := num 4*capLinear two rate
  have rowbound (s : Option Bool) := bounds s q K p a b u v den (succ X) rate hp hb hg hd
  have zeroBound (s : Option Bool) : Γ ⊢[PRAAx] distanceBounded (val s) qzero (two*capLinear two rate) one :=
    distance_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero (shiftBody (factor s)) y) (.eqRefl _) (.eqRefl _)
      (any_pair_linear (shiftBody (factor s)) y rate two X zero hr (rowbound s))
  have sub : Γ ⊢[PRAAx] bounded (qsub (val (some true)) (val (some false))) C one :=
    distance_congr (.eqRefl _) (.eqRefl _) (by dsimp [C]; ipra_ring) (.eqRefl _)
      (distance_triangle_same _ qzero _ _ _ one (le_refl one) (zeroBound (some true))
        (distance_symmetric _ _ _ _ (le_refl one) (zeroBound (some false))))
  have pos : Γ ⊢[PRAAx] le one C := le_trans (Common.one_le_two)
    (le_trans (le_add_right two _) (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right (capLinear two rate) (Common.one_le_succ (num 3)))))
  have rect (s : Bool) := rectangular_at_hyperbola (factor (some s)) (factor none) X y rate two two hr
    (rowbound (some s)) (rowbound none) span
  have inv := PrincipalMobiusCutoffInverse.inverse_unit q X floor p a b u v den (num 8)
    hq hX prec hb hd (Common.one_le_succ (num 7))
  exact lower_congr (raw_prefix q K p a b u v den (succ X) X hq) (.eqRefl _) (.eqRefl _)
    (signed_unit (val none) (val (some true)) (val (some false)) H J C pos sub (rect true) (rect false) inv)

theorem head_floor (q X floor p a b u v den rate : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hX : Γ ⊢[PRAAx] le one X)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den) (hr : Γ ⊢[PRAAx] le one rate)
    (hg : Γ ⊢[PRAAx] gap rate a b) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (prec : Γ ⊢[PRAAx] le (PrincipalMobiusCutoffInverse.precision X (num 8)) p)
    (span : Γ ⊢[PRAAx] le (threshold rate two two) X) :
    let K := rootClock X floor p a b u v den
    Γ ⊢[PRAAx] lower (rawHead X q K p a b u v den) one (denominator rate) := by
  let small := denominatorLinear rate
  let large := denominator rate
  have smallPos : Γ ⊢[PRAAx] le one small :=
    GaussianRationalHorner.positive_product _ _ (Common.one_le_succ (num 3))
      (GaussianRationalHorner.positive_product _ _ (Common.one_le_succ (num 3))
        (le_trans Common.one_le_two (le_add_right two _)))
  have covers : Γ ⊢[PRAAx] le small large :=
    mul_le_mul_left (num 4) (mul_le_mul_left (num 4) (cap_linear_le two rate))
  have largePos : Γ ⊢[PRAAx] le one large := le_trans smallPos covers
  have weak : Γ ⊢[PRAAx] le (one*small) (one*large) := mul_le_mul_left one covers
  exact PrincipalRawPoleSample.lower_weaken _ one large one small largePos smallPos weak
    (head_floor_linear q X floor p a b u v den rate hq hX hb hd hr hg hp prec span)

/-- At or right of 3/2, the same literal finite head has the fixed floor 1/288. -/
theorem three_halves (q X floor p a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hX : Γ ⊢[PRAAx] le one X)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hg : Γ ⊢[PRAAx] le (num 3*b) (two*a)) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (prec : Γ ⊢[PRAAx] le (PrincipalMobiusCutoffInverse.precision X (num 8)) p)
    (span : Γ ⊢[PRAAx] le (threshold two two two) X) :
    let K := rootClock X floor p a b u v den
    Γ ⊢[PRAAx] lower (rawHead X q K p a b u v den) one (num 288) := by
  have half : Γ ⊢[PRAAx] le (two*b) (num 3*b) := by ipra_le sl (zero_le b)
  have margin : Γ ⊢[PRAAx] gap two a b := .andI (mul_le_cancel (le_trans half hg)) hg
  have four : Γ ⊢[PRAAx] unit (two : PTm n) ≐ num 4 := pw_numeral 2 2
  have d : Γ ⊢[PRAAx] denominator (two : PTm n) ≐ num 288 := by
    unfold denominator cap
    exact (congrMul (.eqRefl _) (congrMul (.eqRefl _) (congrAdd (.eqRefl _)
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) four))))).eqTrans (by ipra_ring)
  exact lower_congr (.eqRefl _) (.eqRefl _) d
    (head_floor q X floor p a b u v den two hq hX hb hd Common.one_le_two margin hp prec span)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerHeadFloor
