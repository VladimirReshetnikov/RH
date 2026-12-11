import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyCell
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentGrid

/-! Frequency increments of the literal finite Fourier moment quadrature.
Both frequency values use exactly the same spatial grid and Gaussian
weight. The linear term is the signed imaginary step times the first
moment on that grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierFrequencyGrid

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCyclicExponentialSamples (sampleBound subst_sampleBound)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianFourierDriftFactorization (point_scale)
open GaussianFourierFrequencyCell (original_frequency_increment)
open GaussianFourierGridTelescope (gridData gridBody grid_at subst_gridData step_to_difference)
open GaussianFourierMomentGrid (firstBody first_at zeroMoment firstMoment)
open GaussianFourierPhasePoint (point subst_point)
open GaussianFourierProductCell (observation)
open GaussianInverseBinomialRows (pairAddBody)
open GaussianNameRingLaws (three)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul qmul_canonical positive_product)
open GaussianRationalMatrixFiniteSums (negativeBody)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open QSumTactics (qsum_compile_sub qsum_read_sub qsum_distance_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowError (p R e M H : PTm n) : PTm n :=
  let S := sampleBound R
  three*(S*((e*M)*(e*M))*unit p+(num 6*S+num 9)*(H*H))

def rowDenominator (p H : PTm n) : PTm n := H*H*unit p

ipra_subst rowError [three, unit, pw, subst_ap2, PTm.subst_num]
ipra_subst rowDenominator [unit, pw, subst_ap2]

private theorem frequency_difference_row (negative : Bool) (i p R k e b a C E N c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le one a) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le ((k+e)*(a+C)) (R*(b*E)))
    (small : Γ ⊢[PRAAx] le (e*(a+C)) (b*E))
    (hi : Γ ⊢[PRAAx] lt i N) :
    let x := gridData p R k b a C E N c d
    let y := gridData p R (k+e) b a C E N c d
    let f := gridBody false negative
    let H := b*(E*N)
    let M := (a+C)*N
    Γ ⊢[PRAAx] distanceBounded (inst2 (pairAddBody f (negativeBody f)) i (pairT y x))
      (inst2 (multiplyBody (firstBody negative)) i (pairT (point negative e b) x))
      (rowError p R e M H) (rowDenominator p H) := by
  intro x y f H M
  let A := a*N+C*i
  let B := E*N
  let W := observation negative p R k b A B c d
  let W' := observation negative p R (k+e) b A B c d
  let L := point negative (e*A) H
  let v := point negative e b
  have hA : Γ ⊢[PRAAx] le one A := le_trans (positive_product (Γ := Γ) a N ha hN) (le_add_right _ _)
  have hB := positive_product (Γ := Γ) E N hE hN
  have hM : Γ ⊢[PRAAx] le A M :=
    le_congr (.eqRefl _) (by dsimp only [M]; ipra_ring)
      (add_le_add_left (a*N) (mul_le_mul_left C (le_of_lt hi)))
  have hcap : Γ ⊢[PRAAx] le ((k+e)*A) (R*(b*B)) := le_trans (mul_le_mul_left _ hM)
    (le_congr (by dsimp only [M]; ipra_ring) (by dsimp only [B]; ipra_ring) (mul_le_mul_right N cap))
  have hsmall : Γ ⊢[PRAAx] le (e*A) (b*B) := le_trans (mul_le_mul_left _ hM)
    (le_congr (by dsimp only [M]; ipra_ring) (by dsimp only [B]; ipra_ring) (mul_le_mul_right N small))
  have near := original_frequency_increment negative p R k e b A B c d M hR hb hA hB hc hd hM hcap hsmall
  have step := step_to_difference W' W L (rowError p R e M H) (rowDenominator p H) (qmul_canonical _ _) near
  have left₁ : Γ ⊢[PRAAx] inst2 f i y ≐ W' := grid_at false negative i p R (k+e) b a C E N c d
  have left₀ : Γ ⊢[PRAAx] inst2 f i x ≐ W := grid_at false negative i p R k b a C E N c d
  have left := qsum_read_sub f f i y x left₁ left₀
  have moment := (first_at (Γ := Γ) negative i p R k b a C E N c d).eqTrans
    (qmul_congr (.eqRefl (fraction A B)) left₀)
  have right := (multiply_body_at (Γ := Γ) (firstBody negative) v i x).eqTrans
    ((qmul_congr (.eqRefl v) moment).eqTrans
      ((qmul_associative v (fraction A B) W).eqSymm.eqTrans
        ((qmul_congr (point_scale negative e b A B hb hB) (.eqRefl W)).eqTrans (qmul_commutative L W))))
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) step

/-- The forward frequency difference is the imaginary frequency step
times the first moment, with one explicit relative denominator shared
by the original fine spatial grid. -/
theorem finite_frequency_increment (negative : Bool) (p R k e b a C E N c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le one a) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le ((k+e)*(a+C)) (R*(b*E)))
    (small : Γ ⊢[PRAAx] le (e*(a+C)) (b*E)) :
    let B := E*N
    let H := b*B
    let M := (a+C)*N
    Γ ⊢[PRAAx] distanceBounded (qsub (zeroMoment negative p R (k+e) b a C E N c d) (zeroMoment negative p R k b a C E N c d))
      (qmul (point negative e b) (firstMoment negative p R k b a C E N c d))
      (C*(N*rowError p R e M H)) (B*rowDenominator p H) := by
  intro B H M
  let x := gridData p R k b a C E N c d
  let y := gridData p R (k+e) b a C E N c d
  let f := gridBody false negative
  let g := firstBody negative
  let v := point negative e b
  let d₀ := rowDenominator p H
  let V := fraction C B
  have hB := positive_product (Γ := Γ) E N hE hN
  have hH := positive_product (Γ := Γ) b B hb hB
  have hDen : Γ ⊢[PRAAx] le one d₀ :=
    positive_product _ _ (positive_product H H hH hH) (unit_positive p)
  have rows := qsum_distance_bounded (pairAddBody f (negativeBody f)) (multiplyBody g) N (pairT y x) (pairT v x)
    (rowError p R e M H) d₀ hDen (by
      ipra_enter [hi] with [hR, hb, ha, hE, hN, hc, hd, cap, small] using
        [x, y, v, B, H, M, d₀, subst_gridData, subst_pairT, subst_point, subst_rowError, subst_rowDenominator, PTm.subst_mul, PTm.subst_add]
      let sh (u : PTm n) := Syn.shift u
      have row := frequency_difference_row negative (var 0) (sh p) (sh R) (sh k) (sh e) (sh b) (sh a)
        (sh C) (sh E) (sh N) (sh c) (sh d) hR hb ha hE hN hc hd cap small hi
      simpa only [f, g, sh, Syn.shift] using row)
  have left := qsum_compile_sub (Γ := Γ) f f N y x (.eqRefl (sum f N y)) (.eqRefl (sum f N x))
  have right := sum_multiply (Γ := Γ) g v N x
  have near := distance_congr left.eqSymm right (.eqRefl _) (.eqRefl _) rows
  have panelBound : Γ ⊢[PRAAx] GaussianRationalMetric.bounded V C B :=
    bound_congr (fraction_is_radius_point C B hB).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded C B hB)
  have scaled := distance_mul_left hB hDen panelBound near
  have observedShift := (multiplication_difference (Γ := Γ) V (sum f N y) (sum f N x)).eqSymm
  have observedDrift : Γ ⊢[PRAAx] qmul V (qmul v (sum g N x)) ≐ qmul v (qmul V (sum g N x)) :=
    (qmul_associative V v _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative V v) (.eqRefl _)).eqTrans (qmul_associative v V _))
  exact distance_congr observedShift observedDrift (.eqRefl _) (.eqRefl _) scaled

#print axioms finite_frequency_increment

end LeanProofs.IPRA.Analysis.GaussianFourierFrequencyGrid
