import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TailBlocksSplit

/-!
# The geometric decay of a far block of the window at displacement one

Notation of `TailBlocksSplit`: `X_N = Σ_{i<N} w_i E_J(a_i)` is the window over the first `N`
nodes at the real displacement one, `Y = X_{N+K} - X_N` the real value of the block of nodes
`N ≤ i < N+K`. In the node-first form of `FinitePolePilotTail` the window at the displacement
`h` is `F_N(h) = Σ_{i<N} w_i E_J(h a_i)`, `J = d+1` (`buffer_as_nodes`). Moving the real point
leftwards from displacement one to displacement two multiplies the contribution of a node with
a large Taylor argument by a large factor; this is the finite form of
`y^{-σ} ≤ y^{-σ'} · (2^j n₀)^{-(σ-σ')}` on the dyadic block `j`:

* `double_decay`: `w E_J(1·a) ≤ (2/2^t) · w E_J(2a)` for `w, a ≥ 0`, `a ≥ 2t`, `J ≥ 2t`
  (`FinitePolePilotDecay.contracted_prefix` with the ratio `r = 2`); the truncation order is
  arbitrary beyond `2t`;
* `block_decay`: if every node of the block has Taylor argument at least `2t`
  (`FinitePolePilotTail.argumentFloor` with `A = 2t`), `2t ≤ d+1`, and the long window at
  displacement two is at most `W` (`F_{N+K}(2) ≤ W`), then `Y ≤ 2W/2^t`;
* `block_decay_of_rows`: the displacement-two cap is discharged from the moment table of the LONG
  window `N+K` against a germ `C` with the cap `B` on the disk of radius four at precision
  `P ≥ 5(d+1)` (`WideTransformCap.wide_window_cap`): `Y ≤ 4(B+1)/2^t`.

The dyadic sum over blocks `j = D, D+1, …` of the classical sketch is not needed: the floor `2t`
of the arguments of ALL the nodes beyond `N` already gives the factor `2^{1-t}` for the whole
tail `N ≤ i < N+K`, uniformly in `K`, against a single real-axis value of the long window.

Not proved here: the displayed hypotheses (positivity of the first `N+K` weights and arguments,
the argument floor of the block, `2t ≤ d+1`, and either the displacement-two cap `W` or the moment
table of the long window with the germ data).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TailBlocksDecay

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveExponentialProduct (scalar_le_add)
open GaussianPositiveExponentialTermBound (actual_positive_fraction positive_prefix)
open GaussianPositiveRealArithmetic
  (positive positive_congr positive_multiply positive_one positive_sum positiveTerms natural_representation)
open GaussianRationalExponentialTail (scalarPrefix)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (canonical evaluate qmul qmul_canonical ofGaussian_canonical)
open GaussianRationalMetric (bounded comparison_to_cleared)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_sub_cancel qone subst_qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open FinitePolePilotChain (diskCap disk_cap_at)
open FinitePolePilotDecay (realRows real_sum_monotone scale_monotone contracted_prefix)
open FinitePolePilotNode (gain gain_positive subst_gain fraction_form)
open FinitePolePilotTail (nodeBody nodeData subst_nodeData node_at buffer_as_nodes argumentFloor
  offset_positive_terms positive_terms_mono)
open FinitePolePilotTransfer (coefficientRows)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPositiveLaplaceMoments (shiftedPrefix)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalGaussianRealPart (real_add)
open RationalSupMetric (denominatorOf)
open TailBlocksSplit (block_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The real displacement two. -/
def twoPoint : PTm n := radiusPoint two one
ipra_subst twoPoint [GaussianDominantPairAlgebra.subst_radiusPoint]

theorem two_positive : Γ ⊢[PRAAx] positive (twoPoint : PTm n) :=
  actual_positive_fraction two one (le_refl one)

/-! ### One node -/

/-- `E_J(1·a) ≤ (2/2^t) · E_J(2a)` for a nonnegative real `a ≥ 2t` and `J ≥ 2t`. -/
theorem node_double_decay (a t J : PTm n) (ha : Γ ⊢[PRAAx] positive a)
    (floor : Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint (two*t) one)) (fstT a))
    (hJ : Γ ⊢[PRAAx] le (two*t) J) :
    Γ ⊢[PRAAx] rationalLE (fstT (scalarPrefix (qmul qone a) J))
      (fstT (qmul (gain t) (scalarPrefix (qmul twoPoint a) J))) := by
  let Y := qmul qone a
  let α := GaussianPositiveRealArithmetic.numerator (fstT Y)
  let β := denominatorOf (fstT Y)
  have hβ : Γ ⊢[PRAAx] le one β := RationalArgmin.denominator_positive _
  have hYc : Γ ⊢[PRAAx] canonical Y := qmul_canonical qone a
  have hYp : Γ ⊢[PRAAx] positive Y := positive_multiply _ _ positive_one ha
  have frac : Γ ⊢[PRAAx] Y ≐ radiusPoint α β := fraction_form Y hYp hYc
  have twoCanonical : Γ ⊢[PRAAx] canonical (twoPoint : PTm n) := ofGaussian_canonical _ _ (le_refl one)
  have viaY : Γ ⊢[PRAAx] qmul twoPoint Y ≐ qmul twoPoint a :=
    (qmul_associative twoPoint qone a).eqSymm.eqTrans
      (qmul_congr (qmul_one_right twoPoint twoCanonical) (.eqRefl a))
  have large : Γ ⊢[PRAAx] qmul twoPoint a ≐ radiusPoint (two*α) β :=
    viaY.eqSymm.eqTrans ((qmul_congr (.eqRefl _) frac).eqTrans
      ((radius_multiply two one α β (le_refl one) hβ).eqTrans (radius_congr (.eqRefl _) (one_mul β))))
  have radiusCanonical : Γ ⊢[PRAAx] canonical (radiusPoint (two*t) one) := ofGaussian_canonical _ _ (le_refl one)
  have unitScale : Γ ⊢[PRAAx] qmul qone (radiusPoint (two*t) one) ≐ radiusPoint (two*t) one :=
    (qmul_commutative _ _).eqTrans (qmul_one_right _ radiusCanonical)
  have floorY : Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint (two*t) one)) (fstT Y) :=
    rationalLE_congr (congrFst unitScale) (.eqRefl _)
      (scale_monotone qone (radiusPoint (two*t) one) a positive_one
        (actual_positive_fraction (two*t) one (le_refl one)) ha floor)
  have cleared : Γ ⊢[PRAAx] le (β*(two*t)) (α*one) :=
    comparison_to_cleared _ _ (two*t) α one β (radius_real_representation (two*t) one (le_refl one))
      (natural_representation (fstT Y) hYp.andE₂) floorY
  have hlow : Γ ⊢[PRAAx] le (two*t*β) α := le_congr (by ipra_ring) (by ipra_ring) cleared
  have main := contracted_prefix α β two t J hβ (le_refl two) hlow hJ
  exact rationalLE_congr (congrFst (sum_index_congr scalarBody (.eqRefl J) frac.eqSymm))
    (congrFst (qmul_congr (.eqRefl _) (sum_index_congr scalarBody (.eqRefl J) large.eqSymm))) main

/-- **One node at displacements one and two.** `w E_J(1·a) ≤ (2/2^t) · w E_J(2a)` for `w ≥ 0`,
`a ≥ 2t` and `J ≥ 2t`. -/
theorem double_decay (w a t J : PTm n) (hw : Γ ⊢[PRAAx] positive w) (ha : Γ ⊢[PRAAx] positive a)
    (floor : Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint (two*t) one)) (fstT a))
    (hJ : Γ ⊢[PRAAx] le (two*t) J) :
    Γ ⊢[PRAAx] rationalLE (fstT (qmul w (scalarPrefix (qmul qone a) J)))
      (fstT (qmul (gain t) (qmul w (scalarPrefix (qmul twoPoint a) J)))) := by
  let E := scalarPrefix (qmul qone a) J
  let F := scalarPrefix (qmul twoPoint a) J
  have hE : Γ ⊢[PRAAx] positive E := positive_prefix _ J (positive_multiply _ _ positive_one ha)
  have hF : Γ ⊢[PRAAx] positive F := positive_prefix _ J (positive_multiply _ _ two_positive ha)
  have scaled := scale_monotone w E (qmul (gain t) F) hw hE (positive_multiply _ _ (gain_positive t) hF)
    (node_double_decay a t J ha floor hJ)
  have swap : Γ ⊢[PRAAx] qmul w (qmul (gain t) F) ≐ qmul (gain t) (qmul w F) :=
    (qmul_associative w (gain t) F).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative w (gain t)) (.eqRefl F)).eqTrans (qmul_associative (gain t) w F))
  exact rationalLE_congr (.eqRefl _) (congrFst swap) scaled

/-! ### The block -/

/-- At displacement two every node contribution is a nonnegative real. -/
theorem nodes_positive_two (weight argument : PTm 2) (N J x : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x) :
    Γ ⊢[PRAAx] positiveTerms (nodeBody weight argument) N (nodeData J twoPoint x) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have w0 : Δ ⊢[PRAAx] positive (inst2 weight (var 0) (Syn.shift x)) := hw.allOpen.wk.impE hi
  have a0 : Δ ⊢[PRAAx] positive (inst2 argument (var 0) (Syn.shift x)) := ha.allOpen.wk.impE hi
  have value := positive_congr (node_at (Γ := Δ) weight argument (var 0) (Syn.shift J) twoPoint (Syn.shift x)).eqSymm
    (positive_multiply _ _ w0 (positive_prefix _ (Syn.shift J) (positive_multiply _ _ two_positive a0)))
  simpa only [Δ,Syn.shift,subst_nodeData,subst_twoPoint] using value

private theorem decay_row (weight argument : PTm 2) (N i J x t : PTm n)
    (hwp : Γ ⊢[PRAAx] positive (inst2 weight (N+i) x)) (hap : Γ ⊢[PRAAx] positive (inst2 argument (N+i) x))
    (floor : Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint (two*t) one)) (fstT (inst2 argument (N+i) x)))
    (hJ : Γ ⊢[PRAAx] le (two*t) J) :
    Γ ⊢[PRAAx] rationalLE (fstT (inst2 (offB (nodeBody weight argument)) i (pairT N (nodeData J qone x))))
      (fstT (inst2 (multiplyBody (offB (nodeBody weight argument))) i
        (pairT (gain t) (pairT N (nodeData J twoPoint x))))) := by
  let w := inst2 weight (N+i) x
  let a := inst2 argument (N+i) x
  have left : Γ ⊢[PRAAx] inst2 (offB (nodeBody weight argument)) i (pairT N (nodeData J qone x)) ≐
      qmul w (scalarPrefix (qmul qone a) J) :=
    (offset_at (nodeBody weight argument) N i (nodeData J qone x)).eqTrans (node_at weight argument (N+i) J qone x)
  have right : Γ ⊢[PRAAx] inst2 (multiplyBody (offB (nodeBody weight argument))) i
      (pairT (gain t) (pairT N (nodeData J twoPoint x))) ≐ qmul (gain t) (qmul w (scalarPrefix (qmul twoPoint a) J)) :=
    (multiply_body_at (offB (nodeBody weight argument)) (gain t) i (pairT N (nodeData J twoPoint x))).eqTrans
      (qmul_congr (.eqRefl _) ((offset_at (nodeBody weight argument) N i (nodeData J twoPoint x)).eqTrans
        (node_at weight argument (N+i) J twoPoint x)))
  exact rationalLE_congr (congrFst left).eqSymm (congrFst right).eqSymm (double_decay w a t J hwp hap floor hJ)

private theorem decay_rows (weight argument : PTm 2) (N K J x t : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (N+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (N+K) x)
    (floor : Γ ⊢[PRAAx] argumentFloor argument N K x (two*t)) (hJ : Γ ⊢[PRAAx] le (two*t) J) :
    Γ ⊢[PRAAx] realRows (offB (nodeBody weight argument)) (multiplyBody (offB (nodeBody weight argument))) K
      (pairT N (nodeData J qone x)) (pairT (gain t) (pairT N (nodeData J twoPoint x))) := by
  have hwOff := offset_positive_terms weight N K x hw
  have haOff := offset_positive_terms argument N K x ha
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) := Prf.hyp0
  have hwp : Δ ⊢[PRAAx] positive (inst2 weight (Syn.shift N+var 0) (Syn.shift x)) :=
    positive_congr (offset_at weight (Syn.shift N) (var 0) (Syn.shift x))
      (by simpa only [Δ,Syn.shift,subst_pairT] using hwOff.allOpen.wk.impE hi)
  have hap : Δ ⊢[PRAAx] positive (inst2 argument (Syn.shift N+var 0) (Syn.shift x)) :=
    positive_congr (offset_at argument (Syn.shift N) (var 0) (Syn.shift x))
      (by simpa only [Δ,Syn.shift,subst_pairT] using haOff.allOpen.wk.impE hi)
  have fl : Δ ⊢[PRAAx] rationalLE (fstT (radiusPoint (two*Syn.shift t) one))
      (fstT (inst2 argument (Syn.shift N+var 0) (Syn.shift x))) := by
    simpa [Δ,Syn.shift,one,two] using floor.allOpen.wk.impE hi
  have hJ' : Δ ⊢[PRAAx] le (two*Syn.shift t) (Syn.shift J) := by
    simpa [Δ,Fm.shift,Syn.shift,one,two] using hJ.shift.wk
  simpa only [Δ,Syn.shift,subst_pairT,subst_nodeData,subst_gain,subst_qone,subst_twoPoint] using
    decay_row weight argument (Syn.shift N) (var 0) (Syn.shift J) (Syn.shift x) (Syn.shift t) hwp hap fl hJ'

/-- **The far block at displacement one.** If every node `N ≤ i < N+K` has Taylor argument at
least `2t`, `2t ≤ d+1`, and the window over `N+K` nodes is at most `W` at displacement two, then
the real block value `Y = X_{N+K} - X_N` at displacement one (order `d+1`) is at most `2W/2^t`. -/
theorem block_decay (weight argument : PTm 2) (N K d x t W : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (N+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (N+K) x)
    (floor : Γ ⊢[PRAAx] argumentFloor argument N K x (two*t)) (hJ : Γ ⊢[PRAAx] le (two*t) (succ d))
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (evaluate (buffer weight argument d (N+K) x) twoPoint))
      (fstT (radiusPoint W one))) :
    Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix (offB weight) (offB argument) K (succ d) (pairT N x)))
      (fstT (radiusPoint (two*W) (unit t))) := by
  let nb := nodeBody weight argument
  let D1 := nodeData (succ d) qone x
  let D2 := nodeData (succ d) twoPoint x
  let OFF1 := sum (offB nb) K (pairT N D1)
  let OFF2 := sum (offB nb) K (pairT N D2)
  -- the block in the shifted form is the block in the node form at displacement one
  have asNodes : ∀ M : PTm n, Γ ⊢[PRAAx] shiftedPrefix weight argument M (succ d) x ≐ sum nb M D1 := fun M =>
    (WideTransformCap.value_one weight argument d M x).eqSymm.eqTrans (buffer_as_nodes weight argument d M x qone)
  have blockNodes : Γ ⊢[PRAAx] shiftedPrefix (offB weight) (offB argument) K (succ d) (pairT N x) ≐ OFF1 :=
    (block_difference weight argument N K (succ d) x).eqSymm.eqTrans
      ((qsub_congr (asNodes (N+K)) (asNodes N)).eqTrans
        ((qsub_congr (GaussianRationalMatrixFiniteSums.sum_split nb N K D1) (.eqRefl _)).eqTrans
          (qadd_sub_cancel _ _ (sum_canonical _ _ _))))
  -- node by node: the block at one is at most `2/2^t` times the block at two
  have step1 : Γ ⊢[PRAAx] rationalLE (fstT OFF1) (fstT (qmul (gain t) OFF2)) :=
    rationalLE_congr (.eqRefl _) (congrFst (sum_multiply (offB nb) (gain t) K (pairT N D2)))
      (real_sum_monotone _ _ K _ _ (decay_rows weight argument N K (succ d) x t hw ha floor hJ))
  -- the block at two is at most the long window at two
  have nbPos := nodes_positive_two weight argument (N+K) (succ d) x hw ha
  have offPos : Γ ⊢[PRAAx] positive OFF2 := positive_sum _ _ _ (offset_positive_terms nb N K D2 nbPos)
  have prefPos : Γ ⊢[PRAAx] positive (sum nb N D2) :=
    positive_sum nb N D2 (positive_terms_mono nb N (N+K) D2 (le_add_right N K) nbPos)
  have rep : Γ ⊢[PRAAx] fstT (sum nb (N+K) D2) ≐ RationalArithmetic.add (fstT OFF2) (fstT (sum nb N D2)) :=
    (congrFst ((GaussianRationalMatrixFiniteSums.sum_split nb N K D2).eqTrans
      (GaussianRationalLinearProduct.qadd_commutative _ _))).eqTrans (real_add _ _)
  have offLeFull : Γ ⊢[PRAAx] rationalLE (fstT OFF2) (fstT (sum nb (N+K) D2)) :=
    rationalLE_congr (.eqRefl _) rep.eqSymm
      (scalar_le_add _ _ (sum_canonical (offB nb) K (pairT N D2)).andE₂.andE₁ prefPos.andE₂)
  have capNodes : Γ ⊢[PRAAx] rationalLE (fstT (sum nb (N+K) D2)) (fstT (radiusPoint W one)) :=
    rationalLE_congr (congrFst (buffer_as_nodes weight argument d (N+K) x twoPoint)) (.eqRefl _) cap
  have step2 := scale_monotone (gain t) OFF2 (radiusPoint W one) (gain_positive t) offPos
    (actual_positive_fraction W one (le_refl one)) (transitive offLeFull capNodes)
  have value : Γ ⊢[PRAAx] qmul (gain t) (radiusPoint W one) ≐ radiusPoint (two*W) (unit t) :=
    (radius_multiply two (unit t) W one (unit_positive t) (le_refl one)).eqTrans
      (radius_congr (.eqRefl _) (Common.mul_one_right _))
  exact rationalLE_congr (congrFst blockNodes).eqSymm (congrFst value) (transitive step1 step2)

/-- The displacement-two cap of a window from its moment table (`wide_window_cap`), as a bound on
the real value: `F_N(2) ≤ 2(B+1)`. -/
theorem two_cap_of_rows (weight argument : PTm 2) (N d x C B P : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows weight argument N d x C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ d) P) :
    Γ ⊢[PRAAx] rationalLE (fstT (evaluate (buffer weight argument d N x) twoPoint))
      (fstT (radiusPoint (two*(B+one)) one)) := by
  have e := buffer_as_nodes (Γ := Γ) weight argument d N x twoPoint
  have norm := disk_cap_at _ two one _ one twoPoint
    (WideTransformCap.wide_window_cap weight argument N d x C B P hw ha hC hcan germ rows hP)
    (radius_bounded two one (le_refl one))
  have real := FinitePolePilotDisk.real_of_bounded _ (two*(B+one)) (sum_canonical _ _ _)
    (positive_sum _ _ _ (nodes_positive_two weight argument N (succ d) x hw ha))
    (GaussianRationalReciprocal.bound_congr e (.eqRefl _) (.eqRefl _) norm)
  exact rationalLE_congr (congrFst e).eqSymm (.eqRefl _) real

/-- **The far block from the table of the long window.** With the moment table of the window
over `N+K` nodes against a germ `C` capped by `B` on the disk of radius four, at precision
`P ≥ 5(d+1)`, an argument floor `2t` on the nodes `N ≤ i < N+K` and `2t ≤ d+1`: the real block
value at displacement one is at most `4(B+1)/2^t`. -/
theorem block_decay_of_rows (weight argument : PTm 2) (N K d x C B P t : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (N+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (N+K) x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (rows : Γ ⊢[PRAAx] coefficientRows weight argument (N+K) d x C P)
    (hP : Γ ⊢[PRAAx] le (num 5*succ d) P)
    (floor : Γ ⊢[PRAAx] argumentFloor argument N K x (two*t)) (hJ : Γ ⊢[PRAAx] le (two*t) (succ d)) :
    Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix (offB weight) (offB argument) K (succ d) (pairT N x)))
      (fstT (radiusPoint (two*(two*(B+one))) (unit t))) :=
  block_decay weight argument N K d x t (two*(B+one)) hw ha floor hJ
    (two_cap_of_rows weight argument (N+K) d x C B P hw ha hC hcan germ rows hP)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TailBlocksDecay
