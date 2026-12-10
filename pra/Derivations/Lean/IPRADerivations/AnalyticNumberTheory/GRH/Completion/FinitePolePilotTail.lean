import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotNode
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceDiskReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCoefficientBuffer

/-!
# The tail of a positive Laplace quadrature between two cutoffs, on the inner disk

For weight and argument programs of a positive finite Laplace quadrature, let `F_N` be the
Taylor polynomial of degree `d` of the transform over the first `N` nodes
(`PrimeRemainderLaplaceCoefficientBuffer.buffer`). This module bounds `F_{M+K} - F_M` on the disk
of radius `1/16` in the normalized leftward coordinate:

  `|F_{M+K}(u/16) - F_M(u/16)| ≤ 2W / 2^t`   for `|u| ≤ 1`                    (`tail_distance`)

under the hypotheses

* the weights and Taylor arguments of the first `M+K` nodes are nonnegative reals;
* every node `M+i`, `i < K`, has Taylor argument at least `32 t` (`argumentFloor`);
* the degree satisfies `2t ≤ d+1`;
* the full window is capped at displacement one: `F_{M+K}(1) ≤ W`, stated on the node-first
  form of the polynomial (`nodeBody`).

The proof writes the difference as the Taylor polynomial of the quadrature over the nodes
`M ≤ i < M+K` with arguments contracted by `1/16`, dominates it on the unit disk by its value at
one (`PrimeRemainderPositiveLaplaceDisk.disk_prefix_dominated`), and compares that value node by
node with `2/2^t` times the contribution of the same node to `F_{M+K}(1)`
(`FinitePolePilotNode.weighted_decay`). The degree `d` is not assumed large compared with the
arguments of the far nodes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_multiply)
open GaussianPositiveExponentialProduct (scalar_le_add)
open GaussianPositiveExponentialTermBound (actual_positive_fraction positive_prefix)
open GaussianPositiveRealArithmetic
  (positive positive_congr positive_multiply positive_one positive_sum positive_term positiveTerms subst_positiveTerms)
open GaussianRationalExponentialTail (scalarPrefix)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum
  (sum sum_canonical sum_index_congr termsEqual multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (evaluate positive_product qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_sub_cancel qone subst_qone)
open GaussianReciprocalHorner (qmul_associative)
open FinitePolePilotDecay (realRows real_sum_monotone scale_monotone)
open FinitePolePilotNode (inner inner_positive subst_inner gain gain_positive subst_gain weighted_decay explicit_radius)
open PrimeRemainderLaplaceCoefficientBuffer (buffer evaluate_at)
open PrimeRemainderPositiveLaplaceDisk (diskPrefix disk_prefix_dominated)
open PrimeRemainderPositiveLaplaceDiskReadback (liftedWeight displacedArgument exact_complex_quadrature)
open PrimeRemainderPositiveLaplaceMoments (shiftedBody shiftedPrefix shifted_entry)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalGaussianRealPart (real_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The node-first form of the Taylor polynomial -/

/-- The contribution of the node `i = var 0` at packed data `(J, (z, x))`: weight times the
truncated exponential of order `J` of `z` times the Taylor argument. -/
def nodeBody (weight argument : PTm 2) : PTm 2 := shiftedBody (liftedWeight weight) (displacedArgument argument)

def nodeData (J z x : PTm n) : PTm n := pairT J (pairT z x)
ipra_subst nodeData

private theorem lifted_at (weight : PTm 2) (z i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftedWeight weight) i (pairT z x) ≐ inst2 weight i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT z x] (inst2 weight (var 0) (sndT (var 1))) ≐ inst2 weight i x
  simp only [subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 weight (.eqRefl _) (snd_pair _ _)

private theorem displaced_at (argument : PTm 2) (z i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (displacedArgument argument) i (pairT z x) ≐ qmul z (inst2 argument i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT z x] (qmul (fstT (var 1)) (inst2 argument (var 0) (sndT (var 1)))) ≐
    qmul z (inst2 argument i x)
  simp only [subst_qmul,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr (fst_pair _ _) (congrInst2 argument (.eqRefl _) (snd_pair _ _))

theorem node_at (weight argument : PTm 2) (i J z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (nodeBody weight argument) i (nodeData J z x) ≐
      qmul (inst2 weight i x) (scalarPrefix (qmul z (inst2 argument i x)) J) :=
  (shifted_entry (liftedWeight weight) (displacedArgument argument) i J (pairT z x)).eqTrans
    (qmul_congr (lifted_at weight z i x) (sum_index_congr scalarBody (.eqRefl J) (displaced_at argument z i x)))

/-- The Taylor polynomial of degree `d` over the first `N` nodes, evaluated at `z`, is the sum of
the node contributions of order `d+1`. -/
theorem buffer_as_nodes (weight argument : PTm 2) (d N x z : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer weight argument d N x) z ≐
      sum (nodeBody weight argument) N (nodeData (succ d) z x) :=
  (evaluate_at weight argument d N x z).eqTrans (exact_complex_quadrature weight argument N (succ d) x z).eqSymm

/-- At displacement one every node contribution is a nonnegative real. -/
theorem nodes_positive (weight argument : PTm 2) (N J x : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x) :
    Γ ⊢[PRAAx] positiveTerms (nodeBody weight argument) N (nodeData J qone x) := by
  unfold positiveTerms
  ipra_enter [hi] with [hw, ha]
  exact positive_congr (node_at weight argument (var 0) _ qone _).eqSymm
    (positive_multiply _ _ (positive_term weight _ _ (var 0) hw hi)
      (positive_prefix _ _ (positive_multiply _ _ positive_one (positive_term argument _ _ (var 0) ha hi))))

/-! ### Positivity on a window that starts at `M` -/

theorem offset_positive_terms (f : PTm 2) (M K x : PTm n) (h : Γ ⊢[PRAAx] positiveTerms f (M+K) x) :
    Γ ⊢[PRAAx] positiveTerms (offB f) K (pairT M x) := by
  unfold positiveTerms
  ipra_enter [hi] with [h]
  exact positive_congr (offset_at f _ (var 0) _).eqSymm
    (positive_term f _ _ (_ + var 0) h (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hi)))

theorem positive_terms_mono (f : PTm 2) (M N x : PTm n) (hMN : Γ ⊢[PRAAx] le M N)
    (h : Γ ⊢[PRAAx] positiveTerms f N x) : Γ ⊢[PRAAx] positiveTerms f M x := by
  unfold positiveTerms
  ipra_enter [hin] with [leN := hMN]
  exact h.allOpen.wk.impE (lt_of_lt_of_le Prf.hyp0 leN)

/-! ### The contracted quadrature over the nodes from `M` on -/

/-- The weight of the node `M + i` at packed data `(M, x)`. -/
def offsetWeight (weight : PTm 2) : PTm 2 := offB weight

/-- The Taylor argument of the node `M + i`, contracted by `1/16`, at packed data `(M, x)`. -/
def offsetArgument (argument : PTm 2) : PTm 2 := qmul inner (offB argument)

theorem offset_argument_at (argument : PTm 2) (M i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (offsetArgument argument) i (pairT M x) ≐ qmul inner (inst2 argument (M+i) x) := by
  ipra_congr (qmul inner (var 0) : PTm 1) with [offset_at argument M i x] using [inst2, offsetArgument]

/-- Every node `M + i` with `i < K` has Taylor argument at least `A`. -/
def argumentFloor (argument : PTm 2) (M K x A : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift K) ⟶
    rationalLE (fstT (radiusPoint (Syn.shift A) one)) (fstT (inst2 argument (Syn.shift M+var 0) (Syn.shift x))))
ipra_subst argumentFloor [Syn.subst_shift,Syn.shift_subst]

theorem offset_family_positive (weight argument : PTm 2) (M K x : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (M+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (M+K) x) :
    Γ ⊢[PRAAx] positiveTerms (offsetWeight weight) K (pairT M x) ⋏
      positiveTerms (offsetArgument argument) K (pairT M x) := by
  refine .andI (offset_positive_terms weight M K x hw) ?_
  unfold positiveTerms
  ipra_enter [hi] with [haOff := offset_positive_terms argument M K x ha]
  exact positive_congr (offset_argument_at argument _ (var 0) _).eqSymm
    (positive_multiply _ _ inner_positive
      (positive_congr (offset_at argument _ (var 0) _) (positive_term (offB argument) _ _ (var 0) haOff hi)))

/-- The contribution of the node `M + i` at the displacement `u/16` is the contribution of the
`i`-th node of the contracted family at the displacement `u`. -/
theorem offset_node (weight argument : PTm 2) (M i J u x : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (nodeBody weight argument)) i (pairT M (nodeData J (qmul inner u) x)) ≐
      inst2 (nodeBody (offsetWeight weight) (offsetArgument argument)) i (nodeData J u (pairT M x)) :=
  let a := inst2 argument (M+i) x
  ((offset_at (Γ := Γ) (nodeBody weight argument) M i (nodeData J (qmul inner u) x)).eqTrans
    (node_at weight argument (M+i) J (qmul inner u) x)).eqTrans
    ((qmul_congr (offset_at weight M i x).eqSymm
      (sum_index_congr scalarBody (.eqRefl J)
        ((qmul_congr (qmul_commutative inner u) (.eqRefl a)).eqTrans
          ((qmul_associative u inner a).eqTrans
            (qmul_congr (.eqRefl u) (offset_argument_at argument M i x).eqSymm))))).eqTrans
      (node_at (Γ := Γ) (offsetWeight weight) (offsetArgument argument) i J u (pairT M x)).eqSymm)

private theorem offset_rows (weight argument : PTm 2) (M K J u x : PTm n) :
    Γ ⊢[PRAAx] termsEqual (offB (nodeBody weight argument)) (nodeBody (offsetWeight weight) (offsetArgument argument))
      K (pairT M (nodeData J (qmul inner u) x)) (nodeData J u (pairT M x)) := by
  unfold termsEqual
  ipra_enter []
  exact .impI (offset_node weight argument _ (var 0) _ _ _)

/-! ### Node-by-node decay -/

private theorem decay_row (weight argument : PTm 2) (M i J x t : PTm n)
    (hwp : Γ ⊢[PRAAx] positive (inst2 weight (M+i) x)) (hap : Γ ⊢[PRAAx] positive (inst2 argument (M+i) x))
    (floor : Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint (num 32*t) one)) (fstT (inst2 argument (M+i) x)))
    (hJ : Γ ⊢[PRAAx] le (two*t) J) :
    Γ ⊢[PRAAx] rationalLE
      (fstT (inst2 (shiftedBody (offsetWeight weight) (offsetArgument argument)) i (pairT J (pairT M x))))
      (fstT (inst2 (multiplyBody (offB (nodeBody weight argument))) i
        (pairT (gain t) (pairT M (nodeData J qone x))))) :=
  let w := inst2 weight (M+i) x
  let a := inst2 argument (M+i) x
  rationalLE_congr
    (congrFst ((shifted_entry (offsetWeight weight) (offsetArgument argument) i J (pairT M x)).eqTrans
      (qmul_congr (offset_at weight M i x) (sum_index_congr scalarBody (.eqRefl J) (offset_argument_at argument M i x))))).eqSymm
    (congrFst ((multiply_body_at (offB (nodeBody weight argument)) (gain t) i (pairT M (nodeData J qone x))).eqTrans
      (qmul_congr (.eqRefl _) ((offset_at (nodeBody weight argument) M i (nodeData J qone x)).eqTrans
        (node_at weight argument (M+i) J qone x))))).eqSymm
    (weighted_decay w a t J hwp hap floor hJ)

private theorem decay_rows (weight argument : PTm 2) (M K J x t : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (M+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (M+K) x)
    (floor : Γ ⊢[PRAAx] argumentFloor argument M K x (num 32*t)) (hJ : Γ ⊢[PRAAx] le (two*t) J) :
    Γ ⊢[PRAAx] realRows (shiftedBody (offsetWeight weight) (offsetArgument argument))
      (multiplyBody (offB (nodeBody weight argument))) K (pairT J (pairT M x))
      (pairT (gain t) (pairT M (nodeData J qone x))) := by
  unfold realRows
  ipra_enter [hi] with [hwOff := offset_positive_terms weight M K x hw,
    haOff := offset_positive_terms argument M K x ha, floor, hJ]
  exact decay_row weight argument _ (var 0) _ _ _
    (positive_congr (offset_at weight _ (var 0) _) (positive_term (offB weight) _ _ (var 0) hwOff hi))
    (positive_congr (offset_at argument _ (var 0) _) (positive_term (offB argument) _ _ (var 0) haOff hi))
    (by ipra_elim floor at (var 0) with [hi] using [argumentFloor]) hJ

/-! ### The tail estimate -/

/-- On the disk of radius `1/16` the Taylor polynomials of degree `d` over the first `M+K` and the
first `M` nodes differ by at most `2W/2^t`, if every node from `M` on has Taylor argument at
least `32t`, `2t ≤ d+1`, and the polynomial over `M+K` nodes is at most `W` at displacement one. -/
theorem tail_distance (weight argument : PTm 2) (M K d x u W t : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (M+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (M+K) x)
    (hu : Γ ⊢[PRAAx] bounded u one one)
    (floor : Γ ⊢[PRAAx] argumentFloor argument M K x (num 32*t))
    (hd : Γ ⊢[PRAAx] le (two*t) (succ d))
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (sum (nodeBody weight argument) (M+K) (nodeData (succ d) qone x)))
      (fstT (radiusPoint W one))) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (buffer weight argument d (M+K) x) (qmul inner u))
      (evaluate (buffer weight argument d M x) (qmul inner u)) (two*W) (unit t) :=
  let J := succ d
  let nb := nodeBody weight argument
  let z := qmul inner u
  let y := pairT M x
  let f' := offsetWeight weight
  let h' := offsetArgument argument
  let Dz := nodeData J z x
  let D1 := nodeData J qone x
  let OFF := sum (offB nb) K (pairT M Dz)
  let OFF1 := sum (offB nb) K (pairT M D1)
  -- the difference is the polynomial of the contracted family over the far nodes
  let diff : Γ ⊢[PRAAx] GaussianRationalMetric.qsub (evaluate (buffer weight argument d (M+K) x) z)
      (evaluate (buffer weight argument d M x) z) ≐ OFF :=
    (qsub_congr ((buffer_as_nodes weight argument d (M+K) x z).eqTrans (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) nb M K Dz))
      (buffer_as_nodes weight argument d M x z)).eqTrans (qadd_sub_cancel _ _ (sum_canonical _ _ _))
  let pos := offset_family_positive weight argument M K x hw ha
  -- its value at one is small compared with the full window at displacement one
  let nbPos := nodes_positive weight argument (M+K) J x hw ha
  let offLeFull : Γ ⊢[PRAAx] rationalLE (fstT OFF1) (fstT (sum nb (M+K) D1)) :=
    rationalLE_congr (.eqRefl _)
      ((congrFst ((GaussianRationalMatrixFiniteSums.sum_split nb M K D1).eqTrans
        (GaussianRationalLinearProduct.qadd_commutative _ _))).eqTrans (real_add _ _)).eqSymm
      (scalar_le_add _ _ (sum_canonical (offB nb) K (pairT M D1)).andE₂.andE₁
        (positive_sum nb M D1 (positive_terms_mono nb M (M+K) D1 (le_add_right M K) nbPos)).andE₂)
  bound_congr (diff.eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ K _ _ (offset_rows weight argument M K J u x)).eqTrans
      (exact_complex_quadrature f' h' K J y u))).eqSymm (.eqRefl _) (Common.mul_one_right _)
    (explicit_radius _ _ (two*W) (unit t*one)
      (disk_prefix_dominated f' h' K J y u pos.andE₁ pos.andE₂ hu)
      (positive_product _ _ (unit_positive t) (le_refl one))
      (rationalLE_congr (.eqRefl _) (congrFst (radius_multiply two (unit t) W one (unit_positive t) (le_refl one)))
        (transitive
          (rationalLE_congr (.eqRefl _) (congrFst (sum_multiply (offB nb) (gain t) K (pairT M D1)))
            (real_sum_monotone _ _ K _ _ (decay_rows weight argument M K J x t hw ha floor hd)))
          (scale_monotone (gain t) OFF1 (radiusPoint W one) (gain_positive t)
            (positive_sum _ _ _ (offset_positive_terms nb M K D1 nbPos))
            (actual_positive_fraction W one (le_refl one)) (transitive offLeFull cap)))))

#print axioms tail_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotTail
