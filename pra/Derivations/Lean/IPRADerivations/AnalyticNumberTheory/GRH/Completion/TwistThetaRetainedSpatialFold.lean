import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDualFourierPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeClassParity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaSignedPeriodizedRows
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockReflection
import IPRADerivations.Core.BinderTactics

/-! The signed spatial lattice fold for the actual complex inducing character.
The character's approximate parity is paid once at each occupied cell. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedSpatialFold

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterHalfTurnReadback (halfTurnClock)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalBlockReflection (reflectedBody reflected_at reflected_blocks)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum sum_succ sum_shift_first sum_canonical subst_sum)
open GaussianRationalFlatMatrixSum (flatBody flat_body_at flat_eq_row_first)
open GaussianRationalFubini (columnFirst)
open GaussianRationalHorner (qadd qmul qzero subst_qadd subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left)
open GaussianReciprocalHorner (qmul_associative)
open GeneratedExponentTables (count subst_rawAt)
open RawExponentTableProgram (totientT subst_totientT subst_rawDigit)
open TwistThetaCandidateReadback (primeThetaBody)
open TwistThetaCharacterAmplitudes (characterData rawCharacterBody)
open TwistThetaDualFourierPrefix (original_gaussian_real_unit)
open TwistThetaGaussianParityVariation renaming sample → weight, subst_sample → subst_weight
open TwistThetaNativeClassParity (negativeIndex reflectionBudget native_class_parity)
open TwistThetaNativeParitySign (parityBit paritySign subst_paritySign)
open TwistThetaOriginalCoefficients (originalBody originalData)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaResidueClasses (nativeTwist native_theta_row native_twist_period native_twist_zero subst_nativeTwist)
open TwistThetaSignedPeriodizedRows (reflectedIndex subst_reflectedIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

ipra_subst parityBit [subst_rawDigit, subst_rawAt, subst_totientT, PTm.subst_monus]

def args (q o d c U V p z : PTm n) : PTm n := pairVector 7 ![q,o,d,c,U,V,p,z]
ipra_subst args [pairVector, subst_pairT]

def weighted (q o d c U V p z t : PTm n) : PTm n :=
  qmul (nativeTwist q o d c t) (weight (t*U) V (parityBit q o) z p)
ipra_subst weighted

private def weightedTemplate : PTm 9 :=
  weighted (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 0)

def weightedBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 7 (var 1))) weightedTemplate

theorem weighted_at (q o d c U V p z t : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedBody t (args q o d c U V p z) ≐ weighted q o d c U V p z t := by
  simpa [inst2, weightedBody, weightedTemplate, args, subst_weighted] using
    subst_pairVector_eq (Γ := Γ) weightedTemplate t ![q,o,d,c,U,V,p,z]

def cell (q o d c U V p z k r : PTm n) : PTm n :=
  let P := q*d
  let j := parityBit q o
  qmul (nativeTwist q o d c r)
    (qadd (weight ((k*P+r)*U) V j z p)
      (qmul (paritySign j) (weight (monus (succ k*P) r*U) V j z p)))
ipra_subst cell [PTm.subst_succ, PTm.subst_monus]

private def cellTemplate : PTm 9 :=
  cell (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (fstT (var 0)) (sndT (var 0))

private def cellBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 7 (var 1))) cellTemplate

def matrix : PTm 3 := inst2 cellBody (pairT (var 0) (var 1)) (var 2)

theorem matrix_at (q o d c U V p z k r : PTm n) :
    Γ ⊢[PRAAx] inst3 matrix k r (args q o d c U V p z) ≐ cell q o d c U V p z k r := by
  let x := args q o d c U V p z
  have input : inst3 matrix k r x = inst2 cellBody (pairT k r) x := by
    simp only [matrix, inst3, subst_inst2, subst_pairT, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [input]
  refine (?_ : Γ ⊢[PRAAx] _ ≐ cell q o d c U V p z (fstT (pairT k r)) (sndT (pairT k r))).eqTrans ?_
  · simpa [inst2, cellBody, cellTemplate, x, args, subst_fstT, subst_sndT, subst_cell] using
      subst_pairVector_eq (Γ := Γ) cellTemplate (pairT k r) ![q,o,d,c,U,V,p,z]
  · ipra_congr (cell (var 0) (var 1) (var 2) (var 3) (var 4)
      (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [.eqRefl q, .eqRefl o, .eqRefl d, .eqRefl c, .eqRefl U, .eqRefl V, .eqRefl p, .eqRefl z,
        fst_pair _ _, snd_pair _ _] using [subst_cell]

private theorem reflected_address (P t : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    Γ ⊢[PRAAx] reflectedIndex P t ≐ P*quo t P + negativeIndex P (rem t P) := by
  let k := quo t P
  let r := rem t P
  have hr := le_of_lt (Multiplicative.rem_lt' hP t)
  have hk : Γ ⊢[PRAAx] le r (succ k*P) := by ipra_le! with [hr]
  have rebuild := eq_add_of_le hk
  have lower := eq_add_of_le hr
  have same : Γ ⊢[PRAAx] negativeIndex P r ≐ monus P r :=
    congrMonus (.eqRefl P) (Division.rem_idempotent hP)
  have algebra : Γ ⊢[PRAAx] reflectedIndex P t ≐ P*k+monus P r := by
    unfold reflectedIndex
    have base := succ_mul (Γ := Γ) k P
    dsimp only [k, r] at rebuild lower base
    ipra_lc -natEq rebuild+natEq lower+natEq base
  exact algebra.eqTrans (congrAdd (.eqRefl _) same.eqSymm)

theorem flat_cell_distance (q o d c U V p z s t : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hr : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c)
    (half : Γ ⊢[PRAAx] le (halfTurnClock (totientT q) s) c) (hV : Γ ⊢[PRAAx] le one V) :
    let P := q*d
    Γ ⊢[PRAAx] distanceBounded (inst2 (flatBody matrix) t (pairT P (args q o d c U V p z)))
      (qadd (weighted q o d c U V p z t) (weighted q o d c U V p z (reflectedIndex P t)))
      reflectionBudget (unit s) := by
  intro P
  let k := quo t P
  let r := rem t P
  let b := reflectedIndex P t
  let C := nativeTwist q o d c r
  let j := parityBit q o
  let S := paritySign j
  let w := weight (b*U) V j z p
  have hd' := Common.pos_of_two_le hd.andE₁
  have hP := Common.pos_of_one_le (Common.one_le_mul q d (Common.one_le_of_pos hq) (Common.one_le_of_pos hd'))
  have split := (div_mod_at (x := t) hP).andE₁
  have read : Γ ⊢[PRAAx] k*P+r ≐ t := (congrAdd (mul_comm k P) (.eqRefl r)).eqTrans split.eqSymm
  have forward : Γ ⊢[PRAAx] nativeTwist q o d c t ≐ C := by
    have E : Γ ⊢[PRAAx] t ≐ P*k+r := read.eqSymm.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
    refine (?_ : Γ ⊢[PRAAx] _ ≐ nativeTwist q o d c (P*k+r)).eqTrans (native_twist_period q o d c k r hq hd')
    ipra_congr (nativeTwist (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q, .eqRefl o, .eqRefl d, .eqRefl c, E] using [subst_nativeTwist]
  have backward : Γ ⊢[PRAAx] nativeTwist q o d c b ≐ nativeTwist q o d c (negativeIndex P r) := by
    refine (?_ : Γ ⊢[PRAAx] _ ≐ nativeTwist q o d c (P*k+negativeIndex P r)).eqTrans
      (native_twist_period q o d c k _ hq hd')
    ipra_congr (nativeTwist (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q, .eqRefl o, .eqRefl d, .eqRefl c, reflected_address P t hP] using [subst_nativeTwist]
  have parity := native_class_parity q o d c r s hq ho hd hr hc half
  have coef := distance_congr backward.eqSymm (qmul_commutative S C) (.eqRefl _) (.eqRefl _) parity
  have wcap := (original_gaussian_real_unit (b*U) V j z p hV (Common.eqb_le_one _ _)).andE₂
  have near := GaussianRationalRoundedPower.multiply_distance_bound w _ _ _ _ (unit_positive s) wcap coef
  have product := distance_congr (qmul_commutative w (nativeTwist q o d c b))
    ((qmul_commutative w (qmul C S)).eqTrans (qmul_associative C S w))
    (.eqRefl _) (.eqRefl _) near
  have left := (flat_body_at (Γ := Γ) matrix P t (args q o d c U V p z)).eqTrans (matrix_at q o d c U V p z k r)
  have weightRead : Γ ⊢[PRAAx] weight ((k*P+r)*U) V j z p ≐ weight (t*U) V j z p := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [congrMul read (.eqRefl U), .eqRefl V, .eqRefl j, .eqRefl z, .eqRefl p] using [subst_weight]
  have expand : Γ ⊢[PRAAx] cell q o d c U V p z k r ≐
      qadd (weighted q o d c U V p z t) (qmul C (qmul S w)) := by
    change Γ ⊢[PRAAx] qmul C (qadd (weight ((k*P+r)*U) V j z p) (qmul S w)) ≐ _
    exact (GaussianRationalCoefficientScaling.qmul_add C _ _).eqTrans
      (qadd_congr (qmul_congr forward.eqSymm weightRead) (.eqRefl _))
  let a := weighted q o d c U V p z t
  let F := qmul C (qmul S w)
  let B := weighted q o d c U V p z b
  let D := unit s
  change Γ ⊢[PRAAx] distanceBounded B F reflectionBudget D at product
  have negative := distance_symmetric B F reflectionBudget D (unit_positive s) product
  have unchanged : Γ ⊢[PRAAx] distanceBounded a a zero D := MetricTactics.distance_refl (unit_positive s)
  have both := QSumTactics.qsum_distance_add_same (unit_positive s) unchanged negative
  have readback : Γ ⊢[PRAAx] inst2 (flatBody matrix) t (pairT P (args q o d c U V p z)) ≐ qadd a F :=
    left.eqTrans expand
  change Γ ⊢[PRAAx] distanceBounded _ (qadd a B) reflectionBudget D
  exact distance_congr readback.eqSymm (.eqRefl (qadd a B)) (zero_add reflectionBudget) (.eqRefl D) both

#print axioms flat_cell_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedSpatialFold
