import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistCoefficient

/-!
# The twisted Mellin Dirichlet sum against the residue sum, at the Mellin cutoff

This is `MellinBridgeSum.dirichlet_against_class` for a source with an arbitrary twist `d`.
The Mellin data are matched to the point `s = a/b + i·(u−v)/den` as there (precision `p`,
numerator `mellinPoint a b u v den`, denominator `b·den`); the source has twist `d`, modulus `q`,
logarithm mesh `mesh l`, horizon at least `mesh l·T` and cutoff at least `T`.

* `term_bridge`: for `j < T`, `(count q + 1)` times the Mellin column is within
  `(binaryLength T·2(count q+1))·((b·den)²·(rowCost (j+1) … + 2))/2^p` of
  `atomFactor z B · w(j+1)·residueValue q d (j+1)`: the twisted coefficient identity
  (`MellinTwistCoefficient.twisted_prime_row`) and the power bridge
  (`MellinBridgePower.atom_against_phase`).
* `dirichlet_against_residue`: summed over `j < T`,

      (count q + 1)·dirichletSum  ≈  atomFactor z B · Σ_{i<T} w(i+1)·residueValue q d (i+1)

  within `T·(binaryLength T·2(count q+1))·((b·den)²·(costSum T … + 2))/2^p`.

Not proved here: the size of `costSum T` against `2^p` (as in `MellinBridgeSum`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistBridge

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
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open MellinBridgePower (mellinPoint atomFactor atom_against_phase)
open MellinBridgeSum (costSum row_cost_le dirichlet_at_cutoff)
open MellinTwistCoefficient (residueValue residueBody residue_at twisted_prime_row residue_value_bound)
open PrimeRemainderComplexFiniteEuler (weightBody weight_at entryWeight)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderDirectTwistedFubini (parameters)
open PrimeRemainderMellinCutoffKernel (mask)
open PrimeRemainderMellinDirichletAtom (atom)
open PrimeRemainderMellinFiniteDirichlet (dirichletBody dirichletColumn dirichletSum dirichlet_body_at)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (rowCost)
open RetainedEulerWeightedProduct (logWeight)
open RetainedPrimePowerConvolution (log_weight_bound)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem swap_left (X I Y : PTm n) : Γ ⊢[PRAAx] qmul X (qmul I Y) ≐ qmul I (qmul X Y) :=
  (qmul_associative X I Y).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative X I) (.eqRefl _)).eqTrans (qmul_associative I X Y))

private theorem swap_right (W P V : PTm n) : Γ ⊢[PRAAx] qmul (qmul W P) V ≐ qmul (qmul W V) P :=
  (qmul_associative W P V).eqTrans
    ((qmul_congr (.eqRefl _) (qmul_commutative P V)).eqTrans (qmul_associative W V P).eqSymm)

/-- **One column.** The scaled twisted Mellin column against the atom factor times the residue
term. -/
theorem term_bridge (g : Grid) (pM zM BM : PTm 1) (q d l K p a b u v den T x j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐ p) (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b u v den)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*den)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ d)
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
        (qmul (entryWeight l K p a b u v den (succ j)) (residueValue q d (succ j))))
      ((binaryLength T*(succ (count q)*two))*((b*den*(b*den))*(rowCost (succ j) a b u v den+two))) (unit p) := by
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
  have coeff := twisted_prime_row g.source q d l (succ j) x hm (le_trans hmT hT) twist modulus mesh
    (le_trans (mul_le_mul_left _ hmT) horizon)
  have left : Γ ⊢[PRAAx] qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
      (dirichletColumn g pM zM BM T j x) ≐
      qmul (qmul (logWeight l (succ j)) (residueValue q d (succ j)))
        (atom p (mellinPoint a b u v den) (b*den) (succ j) one) :=
    (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) masked)).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr coeff (.eqRefl _)))
  have near := atom_against_phase p K (succ j) a b u v den hm hb hd paid s s'
  have caps : Γ ⊢[PRAAx] bounded (qmul (logWeight l (succ j)) (residueValue q d (succ j)))
      (binaryLength T*(succ (count q)*two)) one :=
    bounded_product_one (log_weight_bound l (succ j) (binaryLength T)
      (le_trans hmT (binary_length_correct (Γ := Γ) T).andE₁)) (residue_value_bound q d (succ j))
  have scaled := distance_mul_left_one (unit_positive p) caps near
  have right : Γ ⊢[PRAAx] qmul (qmul (logWeight l (succ j)) (residueValue q d (succ j)))
      (qmul (atomFactor (mellinPoint a b u v den) (b*den)) (ComplexQuarticVariation.weightedPhase K p a b u v den (succ j))) ≐
      qmul (atomFactor (mellinPoint a b u v den) (b*den))
        (qmul (entryWeight l K p a b u v den (succ j)) (residueValue q d (succ j))) :=
    (swap_left _ _ _).eqTrans (qmul_congr (.eqRefl _) (swap_right _ _ _))
  exact distance_congr left.eqSymm right (.eqRefl _) (.eqRefl _) scaled

/-- **Sum bridge.** `(count q + 1)` times the twisted Mellin Dirichlet sum against the atom factor
times the residue sum, both cut at the Mellin cutoff `T`. -/
theorem dirichlet_against_residue (g : Grid) (pM zM BM : PTm 1) (q d c l K p a b u v den T x : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐ p) (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b u v den)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*den)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ d)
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
        (sum (residueBody weightBody) T (parameters q d c (PrimeRemainderComplexFiniteEuler.weightData l K p a b u v den))))
      (T*((binaryLength T*(succ (count q)*two))*((b*den*(b*den))*(costSum T a b u v den+two)))) (unit p) := by
  let C := StandardGaussianFiniteFolds.naturalPoint (succ (count q))
  let I := atomFactor (mellinPoint a b u v den) (b*den)
  let f := dirichletBody g pM zM BM
  let h := residueBody weightBody
  let y := pairT T x
  let P := parameters q d c (PrimeRemainderComplexFiniteEuler.weightData l K p a b u v den)
  let A := (binaryLength T*(succ (count q)*two))*((b*den*(b*den))*(costSum T a b u v den+two))
  have lhs : Γ ⊢[PRAAx] qmul C (dirichletSum g pM zM BM T x) ≐ sum (multiplyBody f) T (pairT C y) :=
    (qmul_congr (.eqRefl _) (dirichlet_at_cutoff g pM zM BM T x hT)).eqTrans (sum_multiply f C T y).eqSymm
  have rhs : Γ ⊢[PRAAx] qmul I (sum h T P) ≐ sum (multiplyBody h) T (pairT I P) := (sum_multiply h I T P).eqSymm
  refine distance_congr lhs.eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _)
    (sum_distance_of_counterexample (multiplyBody f) (multiplyBody h) T (pairT C y) (pairT I P) A (unit p)
      (unit_positive p) ?_)
  let w := counterexample (multiplyBody f) (multiplyBody h) T (pairT C y) (pairT I P) A (unit p)
  let Δ := lt w T :: Γ
  have hw : Δ ⊢[PRAAx] lt w T := Prf.hyp0
  have term := term_bridge g pM zM BM q d l K p a b u v den T x w hb.wk hd.wk hP.wk hZ.wk hB.wk
    twist.wk modulus.wk mesh.wk horizon.wk hT.wk paid.wk s.wk s'.wk hw
  have readL : Δ ⊢[PRAAx] inst2 (multiplyBody f) w (pairT C y) ≐ qmul C (dirichletColumn g pM zM BM T w x) :=
    (multiply_body_at f C w y).eqTrans (qmul_congr (.eqRefl _) (dirichlet_body_at g pM zM BM T w x))
  have readR : Δ ⊢[PRAAx] inst2 (multiplyBody h) w (pairT I P) ≐
      qmul I (qmul (entryWeight l K p a b u v den (succ w)) (residueValue q d (succ w))) :=
    (multiply_body_at h I w P).eqTrans (qmul_congr (.eqRefl _)
      ((residue_at weightBody q d c (PrimeRemainderComplexFiniteEuler.weightData l K p a b u v den) w).eqTrans
        (qmul_congr (weight_at l K p a b u v den w) (.eqRefl _))))
  have cost : Δ ⊢[PRAAx] le ((binaryLength T*(succ (count q)*two))*((b*den*(b*den))*(rowCost (succ w) a b u v den+two))) A :=
    mul_le_mul_left _ (mul_le_mul_left _ (add_le_add_right _ (row_cost_le T a b u v den w hw)))
  exact distance_congr readL.eqSymm readR.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_same (unit_positive p) cost term)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistBridge
