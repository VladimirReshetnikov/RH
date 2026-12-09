import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinBridgePower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinBridgeCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinBridgeTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerCharactersSum

/-!
# The finite Mellin Dirichlet sum against the class sum, at the Mellin cutoff

`PrimeRemainderMellinFiniteDirichlet.dirichletSum g p z B T x` is the finite Dirichlet prefix
that the prime Mellin quadrature approaches (`finite_strict_right_dirichlet`):

  `Σ_{j < k} primeRow(j+1) · [j+1 ≤ T] · atom(j+1)`,   `k` the cutoff of the source of `g`.

This module compares it, term by term, with the class sum of `StageOneOverlapClassSum` cut at the
same `T`, at the point `s = a/b + i·(u−v)/den`. The Mellin data are matched to the point by
equations: precision `scalarAt p x = p`, numerator `scalarAt z x = mellinPoint a b u v den`,
denominator `scalarAt B x = b·den`; the source has twist `0`, modulus `q`, logarithm mesh
`mesh l`, horizon at least `mesh l·T` and cutoff at least `T`.

* `column_beyond`: the columns `j ≥ T` vanish (the mask `[j+1 ≤ T]` is `0`), so the Mellin sum
  stops at `T` (`dirichlet_at_cutoff`).
* `term_bridge`: for `j < T`, `(count q + 1)` times the Mellin column is within
  `(binaryLength T·(count q+1))·((b·den)²·(rowCost (j+1) … + 2))/2^p` of
  `atomFactor z B · w(j+1)·progressionValue q (j+1)`: the coefficient identity
  (`MellinBridgeCoefficient.scaled_prime_row`) and the power bridge
  (`MellinBridgePower.atom_against_phase`).
* `dirichlet_against_class`: summed over `j < T`,

      (count q + 1)·dirichletSum  ≈  atomFactor z B · Σ_{i<T} w(i+1)·progressionValue q (i+1)

  within `T·(binaryLength T·(count q+1))·((b·den)²·(costSum T … + 2))/2^p`, where `costSum T`
  is the natural sum of the moduli `rowCost (i+1) a b u v den` over `i < T`.

Not proved here: the twisted part (the source has twist `0`); the size of `costSum T` against
`2^p`; and the passage from the cutoff `T` to the cutoff of the class sum (`MellinBridgeTail`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgeSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_one)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalHorner (qmul qzero qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open MellinBridgeCoefficient (scaled_prime_row)
open MellinBridgePower (mellinPoint atomFactor atom_against_phase)
open MellinBridgeTail (progression_value_bound)
open PrimeRemainderComplexFiniteEuler (weightBody weight_at entryWeight)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderEulerCharacterFubini (parameters)
open PrimeRemainderMellinCutoffKernel (mask)
open PrimeRemainderMellinDirichletAtom (atom)
open PrimeRemainderMellinFiniteDirichlet (dirichletBody dirichletColumn dirichletSum dirichlet_body_at)
open PrimeRemainderMellinPrimeRows (primeRow zero_radius)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open PrimeWindowTowerOrthogonality (progressionBody progression_body_at)
open RawCharacterNamedRationalPower (weightCoordinate weightData)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (rowCost)
open RetainedCharacterProgressionColumn (progressionValue)
open RetainedEulerWeightedProduct (logWeight)
open RetainedPrimePowerConvolution (log_weight_bound)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst weightCoordinate [GaussianDominantPairAlgebra.subst_radiusPoint]
ipra_subst weightData [subst_weightCoordinate,
  RawCharacterNamedAnchorExponential.subst_data]
ipra_subst rowCost [subst_weightData,ComplexPhase.subst_data]

/-! ### The moduli of the rows -/

/-- The packed point `(a, b, u, v, den)`. -/
def costData (a b u v den : PTm n) : PTm n := pairT (pairT a b) (pairT (pairT u v) den)

/-- The modulus `rowCost (i+1) a b u v den` of the weighted phase at the integer `i+1`. -/
def costBody : PTm 2 :=
  let y := var 1
  rowCost (succ (var 0)) (fstT (fstT y)) (sndT (fstT y)) (fstT (fstT (sndT y))) (sndT (fstT (sndT y)))
    (sndT (sndT y))

/-- The natural sum of the moduli of the rows `1 ≤ t ≤ T`. -/
def costSum (T a b u v den : PTm n) : PTm n := ap2 (sumF costBody) T (costData a b u v den)

theorem cost_body_at (a b u v den j : PTm n) :
    Γ ⊢[PRAAx] inst2 costBody j (costData a b u v den) ≐ rowCost (succ j) a b u v den := by
  let y := costData a b u v den
  have ea : Γ ⊢[PRAAx] fstT (fstT y) ≐ a := (congrFst (fst_pair _ _)).eqTrans (fst_pair a b)
  have eb : Γ ⊢[PRAAx] sndT (fstT y) ≐ b := (congrSnd (fst_pair _ _)).eqTrans (snd_pair a b)
  have eu : Γ ⊢[PRAAx] fstT (fstT (sndT y)) ≐ u :=
    (congrFst ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))).eqTrans (fst_pair u v)
  have ev : Γ ⊢[PRAAx] sndT (fstT (sndT y)) ≐ v :=
    (congrSnd ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))).eqTrans (snd_pair u v)
  have ed : Γ ⊢[PRAAx] sndT (sndT y) ≐ den := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have read : Γ ⊢[PRAAx] rowCost (succ j) (fstT (fstT y)) (sndT (fstT y)) (fstT (fstT (sndT y)))
      (sndT (fstT (sndT y))) (sndT (sndT y)) ≐ rowCost (succ j) a b u v den := by
    ipra_congr (rowCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl _,ea,eb,eu,ev,ed] using [subst_rowCost]
  simpa only [inst2,costBody,subst_rowCost,subst_fstT,subst_sndT,Syn.subst_var,PTm.subst_succ,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using read

theorem row_cost_le (T a b u v den j : PTm n) (hj : Γ ⊢[PRAAx] lt j T) :
    Γ ⊢[PRAAx] le (rowCost (succ j) a b u v den) (costSum T a b u v den) :=
  le_congr (cost_body_at a b u v den j) (.eqRefl _) (sum_term_le costBody hj)

/-! ### The Mellin columns beyond the cutoff -/

/-- A Mellin column past the mask cutoff is zero. -/
theorem column_beyond (g : Grid) (pM zM BM : PTm 1) (T x j : PTm n) (hj : Γ ⊢[PRAAx] le T j) :
    Γ ⊢[PRAAx] inst2 (dirichletBody g pM zM BM) j (pairT T x) ≐ qzero := by
  have off : Γ ⊢[PRAAx] mask (succ j) T ≐ zero :=
    eqb_of_ne (.impI (le_lt_absurd _ hj.wk Prf.hyp0))
  have rad : Γ ⊢[PRAAx] radiusPoint (mask (succ j) T) one ≐ qzero :=
    (radius_congr off (.eqRefl one)).eqTrans (zero_radius one (le_refl one))
  exact (dirichlet_body_at g pM zM BM T j x).eqTrans
    ((qmul_congr (.eqRefl _) ((qmul_congr rad (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans
      (qmul_zero_right _))

/-- The Mellin Dirichlet sum stops at the mask cutoff `T ≤ k`. -/
theorem dirichlet_at_cutoff (g : Grid) (pM zM BM : PTm 1) (T x : PTm n)
    (hT : Γ ⊢[PRAAx] le T (scalarAt g.source.cutoff x)) :
    Γ ⊢[PRAAx] dirichletSum g pM zM BM T x ≐ sum (dirichletBody g pM zM BM) T (pairT T x) := by
  refine RetainedGaussianZeroTail.sum_without_zero_tail _ T _ _ hT ?_
  unfold RetainedGaussianZeroTail.zeroTail
  refine .allI (.impI (.impI ?_))
  have z := column_beyond (Γ := le (Syn.shift T) (var 0) :: lt (var 0) (Syn.shift (scalarAt g.source.cutoff x)) ::
    Γ.map Fm.shift) g pM zM BM (Syn.shift T) (Syn.shift x) (var 0) Prf.hyp0
  simpa only [Syn.shift,subst_pairT] using z

/-! ### One column -/

private theorem swap_left (X I Y : PTm n) : Γ ⊢[PRAAx] qmul X (qmul I Y) ≐ qmul I (qmul X Y) :=
  (qmul_associative X I Y).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative X I) (.eqRefl _)).eqTrans (qmul_associative I X Y))

private theorem swap_right (W P V : PTm n) : Γ ⊢[PRAAx] qmul (qmul W P) V ≐ qmul (qmul W V) P :=
  (qmul_associative W P V).eqTrans
    ((qmul_congr (.eqRefl _) (qmul_commutative P V)).eqTrans (qmul_associative W V P).eqSymm)

/-- **One column.** The scaled Mellin column against the atom factor times the class-sum term. -/
theorem term_bridge (g : Grid) (pM zM BM : PTm 1) (q l K p a b u v den T x j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐ p) (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b u v den)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*den)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ zero)
    (modulus : Γ ⊢[PRAAx] scalarAt g.source.modulus x ≐ q)
    (mesh : Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh l)
    (horizon : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh l*T) (scalarAt g.source.horizon x))
    (hT : Γ ⊢[PRAAx] le T (scalarAt g.source.cutoff x))
    (paid : Γ ⊢[PRAAx] le (rawClock p b) K)
    (s : Γ ⊢[PRAAx] separated (mellinPoint a b u v den) (b*den))
    (s' : Γ ⊢[PRAAx] separated (shifted (mellinPoint a b u v den) (b*den)) (b*den))
    (hj : Γ ⊢[PRAAx] lt j T) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q))) (dirichletColumn g pM zM BM T j x))
      (qmul (atomFactor (mellinPoint a b u v den) (b*den))
        (qmul (entryWeight l K p a b u v den (succ j)) (progressionValue q (succ j))))
      ((binaryLength T*succ (count q))*((b*den*(b*den))*(rowCost (succ j) a b u v den+two))) (unit p) := by
  have hm : Γ ⊢[PRAAx] le one (succ j) := Common.one_le_succ j
  have hmT : Γ ⊢[PRAAx] le (succ j) T := hj
  have on : Γ ⊢[PRAAx] radiusPoint (mask (succ j) T) one ≐ radiusPoint one one :=
    radius_congr (eqb_of_eq hmT) (.eqRefl one)
  have atomEq : Γ ⊢[PRAAx] atom (scalarAt pM x) (scalarAt zM x) (scalarAt BM x) (succ j) one ≐
      atom p (mellinPoint a b u v den) (b*den) (succ j) one := by
    ipra_congr (atom (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [hP,hZ,hB,.eqRefl _,.eqRefl _] using [atom,GaussianEulerPowerIncrement.point]
  have masked : Γ ⊢[PRAAx] qmul (radiusPoint (mask (succ j) T) one)
      (atom (scalarAt pM x) (scalarAt zM x) (scalarAt BM x) (succ j) one) ≐
      atom p (mellinPoint a b u v den) (b*den) (succ j) one :=
    (qmul_congr (on.eqTrans radius_one) atomEq).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ (qmul_canonical _ _)))
  have coeff := scaled_prime_row g.source q l (succ j) x hq hm (le_trans hmT hT) twist modulus mesh
    (le_trans (mul_le_mul_left _ hmT) horizon)
  have left : Γ ⊢[PRAAx] qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
      (dirichletColumn g pM zM BM T j x) ≐
      qmul (qmul (logWeight l (succ j)) (progressionValue q (succ j)))
        (atom p (mellinPoint a b u v den) (b*den) (succ j) one) :=
    (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) masked)).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr coeff (.eqRefl _)))
  have near := atom_against_phase p K (succ j) a b u v den hm hb hd paid s s'
  have caps : Γ ⊢[PRAAx] bounded (qmul (logWeight l (succ j)) (progressionValue q (succ j)))
      (binaryLength T*succ (count q)) one :=
    bounded_product_one (log_weight_bound l (succ j) (binaryLength T)
      (le_trans hmT (binary_length_correct (Γ := Γ) T).andE₁)) (progression_value_bound q (succ j))
  have scaled := distance_mul_left_one (unit_positive p) caps near
  have right : Γ ⊢[PRAAx] qmul (qmul (logWeight l (succ j)) (progressionValue q (succ j)))
      (qmul (atomFactor (mellinPoint a b u v den) (b*den)) (ComplexQuarticVariation.weightedPhase K p a b u v den (succ j))) ≐
      qmul (atomFactor (mellinPoint a b u v den) (b*den))
        (qmul (entryWeight l K p a b u v den (succ j)) (progressionValue q (succ j))) :=
    (swap_left _ _ _).eqTrans (qmul_congr (.eqRefl _) (swap_right _ _ _))
  exact distance_congr left.eqSymm right (.eqRefl _) (.eqRefl _) scaled

/-! ### The sum -/

/-- **Sum bridge.** `(count q + 1)` times the Mellin Dirichlet sum against the atom factor times
the class sum, both cut at the Mellin cutoff `T`. -/
theorem dirichlet_against_class (g : Grid) (pM zM BM : PTm 1) (q c l K p a b u v den T x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐ p) (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b u v den)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*den)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ zero)
    (modulus : Γ ⊢[PRAAx] scalarAt g.source.modulus x ≐ q)
    (mesh : Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh l)
    (horizon : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh l*T) (scalarAt g.source.horizon x))
    (hT : Γ ⊢[PRAAx] le T (scalarAt g.source.cutoff x))
    (paid : Γ ⊢[PRAAx] le (rawClock p b) K)
    (s : Γ ⊢[PRAAx] separated (mellinPoint a b u v den) (b*den))
    (s' : Γ ⊢[PRAAx] separated (shifted (mellinPoint a b u v den) (b*den)) (b*den)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q))) (dirichletSum g pM zM BM T x))
      (qmul (atomFactor (mellinPoint a b u v den) (b*den))
        (sum (progressionBody weightBody) T (parameters q c (PrimeRemainderComplexFiniteEuler.weightData l K p a b u v den))))
      (T*((binaryLength T*succ (count q))*((b*den*(b*den))*(costSum T a b u v den+two)))) (unit p) := by
  let C := StandardGaussianFiniteFolds.naturalPoint (succ (count q))
  let I := atomFactor (mellinPoint a b u v den) (b*den)
  let f := dirichletBody g pM zM BM
  let h := progressionBody weightBody
  let y := pairT T x
  let P := parameters q c (PrimeRemainderComplexFiniteEuler.weightData l K p a b u v den)
  let A := (binaryLength T*succ (count q))*((b*den*(b*den))*(costSum T a b u v den+two))
  have lhs : Γ ⊢[PRAAx] qmul C (dirichletSum g pM zM BM T x) ≐ sum (multiplyBody f) T (pairT C y) :=
    (qmul_congr (.eqRefl _) (dirichlet_at_cutoff g pM zM BM T x hT)).eqTrans (sum_multiply f C T y).eqSymm
  have rhs : Γ ⊢[PRAAx] qmul I (sum h T P) ≐ sum (multiplyBody h) T (pairT I P) := (sum_multiply h I T P).eqSymm
  refine distance_congr lhs.eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _)
    (sum_distance_of_counterexample (multiplyBody f) (multiplyBody h) T (pairT C y) (pairT I P) A (unit p)
      (unit_positive p) ?_)
  let w := counterexample (multiplyBody f) (multiplyBody h) T (pairT C y) (pairT I P) A (unit p)
  let Δ := lt w T :: Γ
  have hw : Δ ⊢[PRAAx] lt w T := Prf.hyp0
  have term := term_bridge g pM zM BM q l K p a b u v den T x w hq.wk hb.wk hd.wk hP.wk hZ.wk hB.wk
    twist.wk modulus.wk mesh.wk horizon.wk hT.wk paid.wk s.wk s'.wk hw
  have readL : Δ ⊢[PRAAx] inst2 (multiplyBody f) w (pairT C y) ≐ qmul C (dirichletColumn g pM zM BM T w x) :=
    (multiply_body_at f C w y).eqTrans (qmul_congr (.eqRefl _) (dirichlet_body_at g pM zM BM T w x))
  have readR : Δ ⊢[PRAAx] inst2 (multiplyBody h) w (pairT I P) ≐
      qmul I (qmul (entryWeight l K p a b u v den (succ w)) (progressionValue q (succ w))) :=
    (multiply_body_at h I w P).eqTrans (qmul_congr (.eqRefl _)
      ((progression_body_at weightBody w q c (PrimeRemainderComplexFiniteEuler.weightData l K p a b u v den)).eqTrans
        (qmul_congr (weight_at l K p a b u v den w) (.eqRefl _))))
  have cost : Δ ⊢[PRAAx] le ((binaryLength T*succ (count q))*((b*den*(b*den))*(rowCost (succ w) a b u v den+two))) A :=
    mul_le_mul_left _ (mul_le_mul_left _ (add_le_add_right _ (row_cost_le T a b u v den w hw)))
  exact distance_congr readL.eqSymm readR.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_same (unit_positive p) cost term)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgeSum
