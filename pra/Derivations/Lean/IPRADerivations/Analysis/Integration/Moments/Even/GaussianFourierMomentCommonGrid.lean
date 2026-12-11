import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentFubini
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianEvenMomentSymmetricGrid
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Bounds for retiming the original even Gaussian moment rows to one
sampled decay shared by every Fourier Taylor degree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierMomentCommonGrid

open_ipra
open GaussianEvenMomentIntegrand (clock)
open GaussianEvenMomentSymmetricGrid (literal evaluatorF evaluator_at momentData subst_momentData symmetricGrid symmetric_grid_at)
open GaussianCompactRiemannName (grid sampleBody sampleData sample_body_at subst_sampleData quadrature)
open GaussianFourierMomentFubini (moment momentBody moment_at)
open GaussianRationalFiniteSum (sum)
open QSumTactics (qsum_distance_bounded)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianEulerIntegrandName (decayF decayData subst_originalDecayData)
open GaussianEulerPositiveScalingIntegrand (decay_regular)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameEquivalence (point_at_later)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalRoundedPower (distance_mul_left_one distance_mul_left)
open GaussianRationalRiemannRefinement (weight_bound)
open GaussianRationalRiemannRefinement renaming weight → panelWeight

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weight (p a b c d : PTm n) : PTm n := ap2 decayF p (decayData (c*(a*a)) (d*(b*b)))

ipra_subst weight [subst_originalDecayData]

/-- At a node `a/b` bounded by `T`, changing the original moment's
adaptive clock to a shared decay clock costs at most `2*T^(2*j)/2^p`. -/
theorem original_row_common_clock (p j a b c d T : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le a (T*b)) :
    Γ ⊢[PRAAx] distanceBounded (literal false p j a b c d)
      (qmul (weight p a b c d) (power (fraction a b) (two*j))) (two*pw T (two*j)) (unit p) := by
  let x := decayData (c*(a*a)) (d*(b*b))
  let m := power (fraction a b) (two*j)
  have regular := decay_regular (Γ := Γ) (c*(a*a)) (d*(b*b))
  have later : Γ ⊢[PRAAx] le p (clock p j a b c d) := le_add_right _ _
  have close := point_at_later decayF x p (clock p j a b c d) regular later
  have norm := bounded_power_integer (fraction a b) T (two*j) (fraction_bound a b T hb ha)
  have scaled := distance_mul_left_one (unit_positive p) norm close
  exact distance_congr (.eqRefl _) (qmul_commutative m (weight p a b c d))
    (mul_comm (pw T (two*j)) two) (.eqRefl _) scaled

/-- Both evaluators read the original rational quadrature grid. -/
def nodeF : PR 3 := PTm.toPR (fraction (fstT (var 1)) (sndT (var 1)) : PTm 3)
def weightF : PR 3 := PTm.toPR (weight (var 0) (fstT (var 1)) (sndT (var 1))
  (fstT (var 2)) (sndT (var 2)) : PTm 3)

private theorem node_at (p t x : PTm n) :
    Γ ⊢[PRAAx] ap3 nodeF p t x ≐ fraction (fstT t) (sndT t) := by
  simpa only [nodeF, ap3, subst_fraction, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using toPR_eq (Γ := Γ) (fraction (fstT (var 1)) (sndT (var 1)) : PTm 3) ![p,t,x]

private theorem weight_at (p t c d : PTm n) :
    Γ ⊢[PRAAx] ap3 weightF p t (pairT c d) ≐ weight p (fstT t) (sndT t) c d := by
  have e := toPR_eq (Γ := Γ) (weight (var 0) (fstT (var 1)) (sndT (var 1))
    (fstT (var 2)) (sndT (var 2)) : PTm 3) ![p,t,pairT c d]
  simp only [subst_weight, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e
  have read : Γ ⊢[PRAAx] weight p (fstT t) (sndT t) (fstT (pairT c d)) (sndT (pairT c d)) ≐
      weight p (fstT t) (sndT t) c d := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl _, .eqRefl _, fst_pair _ _, snd_pair _ _]
  exact e.eqTrans read

abbrev nodes : PTm 2 := sampleBody nodeF
abbrev weights : PTm 2 := sampleBody weightF

def commonData (p M a C E c d : PTm n) : PTm n := sampleData p M a C E (pairT c d)
ipra_subst commonData

private theorem common_moment_at (p i j M a C E c d : PTm n) :
    let t := grid i M a C E
    Γ ⊢[PRAAx] inst2 (momentBody nodes weights) i (pairT j (commonData p M a C E c d)) ≐
      qmul (weight p (fstT t) (sndT t) c d) (power (fraction (fstT t) (sndT t)) (two*j)) := by
  intro t
  let x := commonData p M a C E c d
  have aRead := (sample_body_at (Γ := Γ) nodeF i p M a C E (pairT c d)).eqTrans (node_at p t (pairT c d))
  have wRead := (sample_body_at (Γ := Γ) weightF i p M a C E (pairT c d)).eqTrans (weight_at p t c d)
  change Γ ⊢[PRAAx] inst2 nodes i x ≐ fraction (fstT t) (sndT t) at aRead
  exact (moment_at nodes weights i j x).eqTrans (qmul_congr wRead (by
    ipra_congr (power (var 0) (var 1) : PTm 2) with [aRead, .eqRefl _]))

private theorem grid_common_row (p i j M a C E c d T : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le (a+C) (E*T))
    (hi : Γ ⊢[PRAAx] lt i M) :
    let f := sampleBody (evaluatorF false)
    let x := sampleData p M a C E (momentData j c d)
    let y := pairT j (commonData p M a C E c d)
    Γ ⊢[PRAAx] distanceBounded (inst2 f i x) (inst2 (momentBody nodes weights) i y)
      (two*pw T (two*j)) (unit p) := by
  intro f x y
  let t := grid i M a C E
  have ha : Γ ⊢[PRAAx] le (a*M+C*i) ((a+C)*M) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left _ (mul_le_mul_left C (le_of_lt hi)))
  have hx : Γ ⊢[PRAAx] le (fstT t) (T*sndT t) :=
    le_congr (fst_pair _ _).eqSymm ((by ipra_ring : Γ ⊢[PRAAx] E*T*M ≐ T*(E*M)).eqTrans
      (congrMul (.eqRefl T) (snd_pair _ _).eqSymm)) (le_trans ha (mul_le_mul_right M hT))
  have hy : Γ ⊢[PRAAx] le one (sndT t) :=
    le_congr (.eqRefl _) (snd_pair _ _).eqSymm (positive_product _ _ hE hM)
  have l := (sample_body_at (Γ := Γ) (evaluatorF false) i p M a C E (momentData j c d)).eqTrans (evaluator_at false p t j c d)
  exact distance_congr l.eqSymm (common_moment_at p i j M a C E c d).eqSymm (.eqRefl _) (.eqRefl _)
    (original_row_common_clock p j (fstT t) (sndT t) c d T hy hx)

/-- On the original positive grid, the finite Gaussian even-moment
sum can use one decay observation per node for every Taylor degree. -/
theorem common_grid_moment_sum (p j M a C E c d T : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le (a+C) (E*T)) :
    Γ ⊢[PRAAx] distanceBounded
      (sum (sampleBody (evaluatorF false)) M (sampleData p M a C E (momentData j c d)))
      (moment nodes weights j M (commonData p M a C E c d)) (M*(two*pw T (two*j))) (unit p) := by
  refine qsum_distance_bounded (sampleBody (evaluatorF false)) (momentBody nodes weights) M
    (sampleData p M a C E (momentData j c d)) (pairT j (commonData p M a C E c d))
    (two*pw T (two*j)) (unit p) (unit_positive p) ?_
  ipra_enter [hi] with [hM, hE, hT] using [subst_pairT, subst_sampleData, subst_momentData, subst_commonData,
    unit, pw, subst_ap2]
  simp only [← GaussianCompactRiemannName.sample_entry]
  let sh (t : PTm n) := Syn.shift t
  exact grid_common_row (sh p) (var 0) (sh j) (sh M) (sh a) (sh C) (sh E) (sh c) (sh d) (sh T) hM hE hT hi

/-- Apply the original common panel width to the retimed moment sum. -/
def commonQuadrature (p j M a C E c d : PTm n) : PTm n :=
  qmul (panelWeight C E M) (moment nodes weights j M (commonData p M a C E c d))

theorem common_grid_moment_quadrature (p j M a C E c d T : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le (a+C) (E*T)) :
    Γ ⊢[PRAAx] distanceBounded (quadrature (evaluatorF false) p M a C E (momentData j c d))
      (commonQuadrature p j M a C E c d) (C*(two*pw T (two*j))) (E*unit p) := by
  have hEM := positive_product (Γ := Γ) E M hE hM
  have hD := unit_positive (Γ := Γ) p
  have d := distance_mul_left hEM hD (weight_bound C E M hE hM)
    (common_grid_moment_sum p j M a C E c d T hM hE hT)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hEM hD) (positive_product _ _ hE hD)
    (le_of_eq_add (d := zero) (by ipra_ring)) d

/-- Both original reflected halves can use the same positive-node
quadrature for the even moment. -/
theorem symmetric_grid_common_moment (p j M a C E c d T : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le (a+C) (E*T)) :
    let q := commonQuadrature p j M a C E c d
    Γ ⊢[PRAAx] distanceBounded (symmetricGrid p M a C E j c d) (qadd q q)
      (two*(C*(two*pw T (two*j)))) (E*unit p) := by
  intro q
  have hD := positive_product (Γ := Γ) E (unit p) hE (unit_positive p)
  have e := common_grid_moment_quadrature p j M a C E c d T hM hE hT
  exact distance_congr (symmetric_grid_at p M a C E j c d).eqSymm (.eqRefl _)
    (by ipra_ring) (.eqRefl _) (QSumTactics.qsum_distance_add_same hD e e)

/-- One input precision pays the decay retiming for all even degrees up
to `2*J` on this compact grid. -/
def sharedPrecision (s J T : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (num 4*T*pw T (two*J)) s

theorem symmetric_grid_shared_precision (s j J M a C E c d T : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le (a+C) (E*T))
    (hTpos : Γ ⊢[PRAAx] le one T) (hj : Γ ⊢[PRAAx] le j J) :
    let p := sharedPrecision s J T
    let q := commonQuadrature p j M a C E c d
    Γ ⊢[PRAAx] distanceBounded (symmetricGrid p M a C E j c d) (qadd q q) one (unit s) := by
  intro p q
  let cost := num 4*T*pw T (two*J)
  have width := le_trans (le_add_left C a) hT
  have powers := GaussianFactorBudget.power_monotone_length T (two*j) (two*J) hTpos (mul_le_mul_left two hj)
  have cap : Γ ⊢[PRAAx] le (two*(C*(two*pw T (two*j)))) (E*cost) :=
    le_congr (by ipra_ring) (by unfold cost; ipra_ring)
      (mul_le_mul_left (num 4) (Common.mul_le_mul width powers))
  have funding : Γ ⊢[PRAAx] le (cost*unit s) (unit p) := GaussianFastValueCut.query_budget cost s
  have pay : Γ ⊢[PRAAx] le (two*(C*(two*pw T (two*j)))*unit s) (one*(E*unit p)) :=
    le_trans (mul_le_mul_right (unit s) cap)
      (le_congr (by ipra_ring) (one_mul _).eqSymm (mul_le_mul_left E funding))
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hE (unit_positive p)) (unit_positive s) pay
    (symmetric_grid_common_moment p j M a C E c d T hM hE hT)

#print axioms symmetric_grid_shared_precision

#print axioms symmetric_grid_common_moment
#print axioms common_grid_moment_sum
#print axioms original_row_common_clock

end LeanProofs.IPRA.Analysis.GaussianFourierMomentCommonGrid
