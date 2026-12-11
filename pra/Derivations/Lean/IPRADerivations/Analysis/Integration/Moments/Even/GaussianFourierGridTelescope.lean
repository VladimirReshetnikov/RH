import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierProductCell
import IPRADerivations.Analysis.Series.Telescoping.GaussianRationalParameterTelescope

/-! The local Gaussian Fourier derivative comparison telescopes along an
arbitrary positive rational grid with a common radius and an explicit
sum of cell errors. The integrand and its drift use the identical named
Gaussian and phase samples. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierGridTelescope

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (grid sampleBody sampleData sample_body_at subst_sampleData)
open GaussianCyclicExponentialSamples (sampleBound subst_sampleBound)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFourierMomentCommonGrid (weight)
open GaussianFourierPhaseIncrement (phase)
open GaussianFourierProductCell (observation original_product_linear_increment)
open GaussianNameRingLaws (three)
open GaussianFourierPhasePoint (point subst_point)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (canonical qadd qmul qmul_canonical positive_product)
open GaussianRationalMetric (distanceBounded qsub subst_qnegative)
open GaussianRationalParameterTelescope (forward forward_at forward_sum)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qone qadd_congr qsub_congr qadd_sub_cancel subst_qone)
open GaussianReciprocalHorner (qadd_commutative qmul_one_right)
open GaussianReconstructionRoots (difference_chain)
open QSumTactics (qsum_distance_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nodeValue (drift negative : Bool) (p A B R k b c d C : PTm n) : PTm n :=
  let w := observation negative p R k b A B c d
  if drift then
    qmul w (qadd (decayPoint (two*c*A*C) (d*(B*B))) (point negative (k*C) (b*B)))
  else w

@[simp] theorem subst_nodeValue {m : ℕ} (σ : Fin n → PTm m) (drift negative : Bool)
    (p A B R k b c d C : PTm n) :
    Syn.subst σ (nodeValue drift negative p A B R k b c d C) =
      nodeValue drift negative (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ B)
        (Syn.subst σ R) (Syn.subst σ k) (Syn.subst σ b) (Syn.subst σ c) (Syn.subst σ d) (Syn.subst σ C) := by
  cases drift <;>
    simp only [nodeValue, Bool.false_eq_true, if_false, if_true, observation, weight, phase,
      GaussianRadiusExponentialName.sample, GaussianRadiusExponentialName.subst_data, decayPoint,
      GaussianEulerIntegrandName.decayData, GaussianGammaFiniteApproximantName.exponentialInputData,
      GaussianNameBounds.subst_U, subst_point, GaussianRationalHorner.subst_qmul,
      GaussianRationalHorner.subst_qadd, subst_qnegative, GaussianPositiveRationalLogarithm.subst_fraction,
      subst_ap2, PTm.subst_mul, two, one, PTm.subst_succ, PTm.subst_zero]

def parameters (R k b c d C : PTm n) : PTm n := pairT R (pairT k (pairT b (pairT c (pairT d C))))
ipra_subst parameters

def evaluator (drift negative : Bool) : PR 3 := PTm.toPR
  (let x := var 2
   let y := sndT (sndT x)
   let z := sndT (sndT y)
   nodeValue drift negative (var 0) (fstT (var 1)) (sndT (var 1))
     (fstT x) (fstT (sndT x)) (fstT y) (fstT (sndT y)) (fstT z) (sndT z) : PTm 3)

private theorem evaluator_at (drift negative : Bool) (p t R k b c d C : PTm n) :
    Γ ⊢[PRAAx] ap3 (evaluator drift negative) p t (parameters R k b c d C) ≐
      nodeValue drift negative p (fstT t) (sndT t) R k b c d C := by
  have read := toPR_pairVector3_eq (Γ := Γ) (k := 5)
    (nodeValue drift negative (var 0) (fstT (var 1)) (sndT (var 1))
      (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)) p t ![R, k, b, c, d, C]
  simp only [subst_nodeValue, subst_fstT, subst_sndT, Syn.subst_var] at read
  exact read

def gridData (p R k b a C E N c d : PTm n) : PTm n :=
  sampleData p N a C E (parameters R k b c d C)
ipra_subst gridData

def gridBody (drift negative : Bool) : PTm 2 := sampleBody (evaluator drift negative)

theorem grid_at (drift negative : Bool) (i p R k b a C E N c d : PTm n) :
    Γ ⊢[PRAAx] inst2 (gridBody drift negative) i (gridData p R k b a C E N c d) ≐
      nodeValue drift negative p (a*N+C*i) (E*N) R k b c d C := by
  let t := grid i N a C E
  have left : Γ ⊢[PRAAx] fstT t ≐ a*N+C*i := fst_pair _ _
  have right : Γ ⊢[PRAAx] sndT t ≐ E*N := snd_pair _ _
  refine (sample_body_at (evaluator drift negative) i p N a C E (parameters R k b c d C)).eqTrans
    ((evaluator_at drift negative p t R k b c d C).eqTrans ?_)
  ipra_congr (nodeValue drift negative (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [.eqRefl p, left, right, .eqRefl R, .eqRefl k, .eqRefl b, .eqRefl c, .eqRefl d, .eqRefl C]
    using [subst_nodeValue]

def cellDenominator (p b B d : PTm n) : PTm n :=
  let D := d*(B*B)
  let H := b*B
  (D*D)*(H*H)*unit p

def cellNumerator (p R k b C B c d M : PTm n) : PTm n :=
  let D := d*(B*B)
  let H := b*B
  let S := sampleBound R
  let P := k*C
  let U := unit p
  let G := (three*(c*M*(c*M))+three*c*D)*(C*C)*U+num 20*(D*D)
  let J := S*(P*P)*U+(num 6*S+num 9)*(H*H)
  G*(H*H)*S+num 6*(J*(D*D))+(three*S)*((c*M*C)*P)*(D*H*U)

ipra_subst cellDenominator [unit, pw, subst_ap2]
ipra_subst cellNumerator [three, unit, pw, subst_ap2, PTm.subst_num]

theorem cell_den_positive (p b B d : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (cellDenominator p b B d) := by
  have D := positive_product d (B*B) hd (positive_product B B hB hB)
  have H := positive_product b B hb hB
  exact positive_product _ _ (positive_product _ _ (positive_product _ _ D D) (positive_product _ _ H H))
    (unit_positive p)

private theorem step_to_difference (u v L A D : PTm n) (hv : Γ ⊢[PRAAx] canonical v)
    (h : Γ ⊢[PRAAx] distanceBounded u (qmul v (qadd qone L)) A D) :
    Γ ⊢[PRAAx] distanceBounded (qsub u v) (qmul v L) A D := by
  let w := qmul v L
  let t := qadd v w
  have step : Γ ⊢[PRAAx] qmul v (qadd qone L) ≐ t :=
    (qmul_add v qone L).eqTrans (qadd_congr (qmul_one_right v hv) (.eqRefl w))
  have drift : Γ ⊢[PRAAx] qsub t v ≐ w := qadd_sub_cancel v w (qmul_canonical _ _)
  have inc : Γ ⊢[PRAAx] qsub u v ≐ qadd w (qsub u t) :=
    (difference_chain u t v).eqSymm.eqTrans
      ((qadd_congr (.eqRefl _) drift).eqTrans (qadd_commutative (qsub u t) w))
  have residual := (qsub_congr inc (.eqRefl w)).eqTrans (qadd_sub_cancel w (qsub u t)
    (GaussianRationalMetric.qsub_canonical _ _))
  exact bound_congr (residual.eqTrans (qsub_congr (.eqRefl u) step.eqSymm)).eqSymm (.eqRefl _) (.eqRefl _) h

private theorem cell_error (negative : Bool) (i p R k b a C E N c d M : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le one a) (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hM : Γ ⊢[PRAAx] le (two*((a+C)*N)+C) M)
    (phaseCap : Γ ⊢[PRAAx] le (k*((a+C)*N)) (R*(b*(E*N))))
    (small : Γ ⊢[PRAAx] le (c*(C*M)) (d*((E*N)*(E*N))))
    (phaseSmall : Γ ⊢[PRAAx] le (k*C) (b*(E*N)))
    (hi : Γ ⊢[PRAAx] lt i N) :
    let B := E*N
    let x := gridData p R k b a C E N c d
    Γ ⊢[PRAAx] distanceBounded (inst2 (forward (gridBody false negative)) i x) (inst2 (gridBody true negative) i x)
      (cellNumerator p R k b C B c d M) (cellDenominator p b B d) := by
  intro B x
  let A := a*N+C*i
  let D := d*(B*B)
  let H := b*B
  let U := unit p
  let S := sampleBound R
  let P := k*C
  let L := two*c*A*C
  let G := (three*(c*M*(c*M))+three*c*D)*(C*C)*U+num 20*(D*D)
  let J := S*(P*P)*U+(num 6*S+num 9)*(H*H)
  have endRow : Γ ⊢[PRAAx] le (A+C) ((a+C)*N) :=
    le_congr (by dsimp only [A]; ipra_ring) (by ipra_ring)
      (add_le_add_left (a*N) (mul_le_mul_left C hi))
  have posA : Γ ⊢[PRAAx] le one A := le_trans (positive_product _ _ ha hN) (le_add_right _ _)
  have hB := positive_product (Γ := Γ) E N hE hN
  have hDn := cell_den_positive p b B d hb hB hd
  have cap : Γ ⊢[PRAAx] le (two*A+C) M :=
    le_trans (add_le_add_right C (mul_le_mul_left two (le_trans (le_add_right A C) endRow))) hM
  have raw := original_product_linear_increment negative p R k b A C B c d M hR hb posA hC hB hc hd cap
    (le_trans (mul_le_mul_left k endRow) phaseCap)
    (le_trans (mul_le_mul_left c (mul_le_mul_left C cap)) small) phaseSmall
  have boundedLin : Γ ⊢[PRAAx] le L (c*M*C) :=
    le_congr (by dsimp only [L]; ipra_ring) (.eqRefl _)
      (mul_le_mul_right C (mul_le_mul_left c (le_trans (le_add_right _ _) cap)))
  have budget : Γ ⊢[PRAAx] le (G*(H*H)*S+num 6*(J*(D*D))+(three*S)*(L*P)*(D*H*U))
      (cellNumerator p R k b C B c d M) :=
    add_le_add_left _ (mul_le_mul_right _ (mul_le_mul_left _ (mul_le_mul_right P boundedLin)))
  have ready := step_to_difference _ _ _ _ _ (qmul_canonical _ _) (distance_radius_mono_same hDn budget raw)
  have left := grid_at (Γ := Γ) false negative i p R k b a C E N c d
  have right := grid_at (Γ := Γ) false negative (succ i) p R k b a C E N c d
  have drift := grid_at (Γ := Γ) true negative i p R k b a C E N c d
  have next : Γ ⊢[PRAAx] nodeValue false negative p (a*N+C*succ i) B R k b c d C ≐
      observation negative p R k b (A+C) B c d := by
    change Γ ⊢[PRAAx] nodeValue false negative p (a*N+C*succ i) B R k b c d C ≐
      nodeValue false negative p (A+C) B R k b c d C
    ipra_congr (nodeValue false negative (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [.eqRefl p, (by dsimp only [A]; ipra_ring), .eqRefl B, .eqRefl R, .eqRefl k, .eqRefl b,
        .eqRefl c, .eqRefl d, .eqRefl C] using [subst_nodeValue]
  rw [forward_at]
  exact distance_congr (qsub_congr (right.eqTrans next).eqSymm left.eqSymm) drift.eqSymm (.eqRefl _) (.eqRefl _) ready

/-- The discrete integral of the native derivative over the actual
Gaussian Fourier grid agrees with the finite endpoint difference to the
stated sum of local errors. -/
theorem finite_fourier_integration_by_parts (negative : Bool) (p R k b a C E N c d M : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le one a) (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hM : Γ ⊢[PRAAx] le (two*((a+C)*N)+C) M)
    (phaseCap : Γ ⊢[PRAAx] le (k*((a+C)*N)) (R*(b*(E*N))))
    (small : Γ ⊢[PRAAx] le (c*(C*M)) (d*((E*N)*(E*N))))
    (phaseSmall : Γ ⊢[PRAAx] le (k*C) (b*(E*N))) :
    let x := gridData p R k b a C E N c d
    let f := gridBody false negative
    let g := gridBody true negative
    Γ ⊢[PRAAx] distanceBounded (qsub (inst2 f N x) (inst2 f zero x)) (sum g N x)
      (N*cellNumerator p R k b C (E*N) c d M) (cellDenominator p b (E*N) d) := by
  intro x f g
  have hB := positive_product (Γ := Γ) E N hE hN
  have hDn := cell_den_positive p b (E*N) d hb hB hd
  have finite := qsum_distance_bounded (forward f) g N x x
    (cellNumerator p R k b C (E*N) c d M) (cellDenominator p b (E*N) d) hDn (by
    ipra_enter [hi] with [hR, hb, ha, hC, hE, hN, hc, hd, hM, phaseCap, small, phaseSmall] using
      [x, subst_gridData, subst_cellNumerator, subst_cellDenominator, PTm.subst_mul, PTm.subst_add,
        two, one, PTm.subst_succ, PTm.subst_zero]
    let sh (w : PTm n) := Syn.shift w
    have row := cell_error negative (var 0) (sh p) (sh R) (sh k) (sh b) (sh a) (sh C) (sh E) (sh N)
      (sh c) (sh d) (sh M) hR hb ha hC hE hN hc hd hM phaseCap small phaseSmall hi
    simpa only [forward_at, f, g, sh, Syn.shift] using row)
  exact distance_congr (forward_sum f N x) (.eqRefl _) (.eqRefl _) (.eqRefl _) finite

#print axioms finite_fourier_integration_by_parts

end LeanProofs.IPRA.Analysis.GaussianFourierGridTelescope
