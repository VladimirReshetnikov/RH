import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedWeightedDyadicRows
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianDirichletInverseLower
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianDyadicHyperbolaTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawPoleSample

/-! A positive Euclidean lower bound on the original finite Dirichlet
head for a retained character at every rational point to the right of
one. The cutoff and all sampler precisions admit arbitrary later
external floors. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMobiusRightStripLower

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalFiniteSum (sum sum_congr_bounded sum_zero)
open GaussianRationalDistanceOrder (distance_triangle_same distance_congr distance_symmetric)
open GaussianCoefficientNameBounds (unit)
open GaussianDyadicRowTail (rows)
open GaussianDyadicPrefixBounds (any_pair_linear cap capLinear cap_linear_le)
open GaussianMobiusHyperbola (plain weighted plain_at)
open RetainedMobiusReciprocal (row data subst_data row_at)
open RetainedMobiusCutoffInverse (rootClock precision inverse_unit)
open GaussianMobiusCutoffInverse (hyperbola)
open GaussianDyadicHyperbolaTail (threshold rectangular_at_hyperbola)
open GeneratedExponentTables (count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RawCharacterDyadicRate (gap)
open CorrectedCharacterWeightedTail (body)
open ChangedLevelPrimePrefix (prefixData subst_prefixData source_row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem plain_prefix (q o c K p a b u v den B X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sum (shiftBody (plain row)) X (pairT B (data q o c K p a b u v den)) ≐
      sum body X (prefixData q o c K p a b u v den) := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  let y := data (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
  have raw := (plain_at (Γ := Δ) row (sh B) y (succ i)).eqTrans
    (row_at (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) (succ i))
  have orig := source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i
    (Common.pos_of_one_le (Γ := Δ) (Order.shift_one_le hq).wk)
  simpa only [i,y,Δ,sh,Syn.shift,inst2_shiftBody,subst_pairT,subst_data,subst_prefixData] using raw.eqTrans orig.eqSymm

/-- The same denominator works at all points and every retained
ordinal with exponent at least 1+1/rate. -/
def denominator (rate : PTm n) := num 4*(num 4*cap two rate)

/-- The same head floor with a linear budget for the two inverse prefixes. -/
def denominatorLinear (rate : PTm n) := num 4*(num 4*capLinear two rate)

/-- The literal character head at its actual finite cutoff and
sampler clocks has norm at least 1/denominator(rate). -/
theorem finite_head_linear (q o c X floor p a b u v den rate : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] le one rate) (hg : Γ ⊢[PRAAx] gap rate a b) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one den) (hX : Γ ⊢[PRAAx] le (threshold rate two two) X)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) (hchar : Γ ⊢[PRAAx] le (num 552) c)
    (hp : Γ ⊢[PRAAx] le (precision X) p) (hphase : Γ ⊢[PRAAx] le (num 7) p) :
    let K := rootClock X floor p a b u v den
    Γ ⊢[PRAAx] lower (sum body X (prefixData q o c K p a b u v den)) one (denominatorLinear rate) := by
  let K := rootClock X floor p a b u v den
  let raw := data q o c K p a b u v den
  let x := pairT (succ X) raw
  let w := shiftBody (plain row)
  let vrow (s : Bool) := shiftBody (weighted s row)
  let L := sum w X x
  let S (s : Bool) := sum (vrow s) X x
  let H (s : Bool) := hyperbola s row raw (succ X) X
  let C := num 4*capLinear two rate
  have live (s : Option Bool) := RetainedWeightedDyadicRows.bounds s q o c K p a b u v den (succ X) rate
    hq ho hchar hphase hb hg hd
  have signed (s : Bool) : Γ ⊢[PRAAx] rows (vrow s) x rate two := live (some s)
  have main : Γ ⊢[PRAAx] rows w x rate two := live none
  have rect (s : Bool) : Γ ⊢[PRAAx] distanceBounded (qmul (S s) L) (H s) one (num 16) :=
    rectangular_at_hyperbola (weighted s row) (plain row) X x rate two two hr (signed s) main hX
  have posX : Γ ⊢[PRAAx] le one X := le_trans
    (positive_product _ _ (GaussianCoefficientNameBounds.unit_positive _) (GaussianCoefficientNameBounds.unit_positive _)) hX
  have inv := inverse_unit q o c X floor p a b u v den hq ho posX hc hp hb hd
  have size (s : Bool) : Γ ⊢[PRAAx] distanceBounded (S s) qzero (two*capLinear two rate) one :=
    distance_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero (vrow s) x) (.eqRefl _) (.eqRefl _)
      (any_pair_linear (vrow s) x rate two X zero hr (signed s))
  have both : Γ ⊢[PRAAx] distanceBounded (S true) (S false) C one :=
    distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [C]; ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ (le_refl one) (size true)
        (distance_symmetric _ _ _ _ (le_refl one) (size false)))
  have h2 : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have cpos : Γ ⊢[PRAAx] le one C := positive_product _ _ (Common.one_le_succ (num 3)) (le_trans h2 (le_add_right _ _))
  have head := GaussianDirichletInverseLower.signed_unit L (S true) (S false) (H true) (H false) C
    cpos both (rect true) (rect false) inv
  exact lower_congr (plain_prefix q o c K p a b u v den (succ X) X hq) (.eqRefl _) (.eqRefl _) head

theorem finite_head (q o c X floor p a b u v den rate : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] le one rate) (hg : Γ ⊢[PRAAx] gap rate a b) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one den) (hX : Γ ⊢[PRAAx] le (threshold rate two two) X)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) (hchar : Γ ⊢[PRAAx] le (num 552) c)
    (hp : Γ ⊢[PRAAx] le (precision X) p) (hphase : Γ ⊢[PRAAx] le (num 7) p) :
    let K := rootClock X floor p a b u v den
    Γ ⊢[PRAAx] lower (sum body X (prefixData q o c K p a b u v den)) one (denominator rate) := by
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
    (finite_head_linear q o c X floor p a b u v den rate hq ho hr hg hb hd hX hc hchar hp hphase)

/-- The denominator 288 is independent of the original unreduced grid
denominator and both coordinates of every vertex with real part at least 3/2. -/
theorem finite_head_three_halves (q o c X floor p a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hab : Γ ⊢[PRAAx] le b a) (h32 : Γ ⊢[PRAAx] le (num 3*b) (two*a)) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one den) (hX : Γ ⊢[PRAAx] le (threshold two two two) X)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) (hchar : Γ ⊢[PRAAx] le (num 552) c)
    (hp : Γ ⊢[PRAAx] le (precision X) p) (hphase : Γ ⊢[PRAAx] le (num 7) p) :
    let K := rootClock X floor p a b u v den
    Γ ⊢[PRAAx] lower (sum body X (prefixData q o c K p a b u v den)) one (num 288) := by
  have hw : Γ ⊢[PRAAx] unit two ≐ num 4 := pw_numeral 2 2
  have scale : Γ ⊢[PRAAx] denominator two ≐ num 288 :=
    (congrMul (.eqRefl (num 4)) (congrMul (.eqRefl (num 4))
      (congrAdd (.eqRefl two) (congrMul (.eqRefl two) (congrMul (.eqRefl two) hw))))).eqTrans (by ipra_ring)
  exact lower_congr (.eqRefl _) (.eqRefl _) scale
    (finite_head q o c X floor p a b u v den two hq ho (Common.one_le_succ one) (.andI hab h32)
      hb hd hX hc hchar hp hphase)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMobiusRightStripLower
