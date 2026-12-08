import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwoRadiusPropagation

/-!
# The local transfer law of the finite continuation

For iteration the agreement of a window with a germ is observed in a bounded form: the table of
coefficient comparisons

  `|c_j(F_N) - c_j(C)| ≤ 8^j / 2^p`   for `j ≤ d`                       (`coefficientRows`),

which is the Cauchy estimate of an agreement `2^-p` on the inner disk `|z| ≤ 1/8`. This module
proves the two conversions and the transfer between consecutive centers:

* `disk_of_coefficients`: the table at precision `p ≥ d+1` gives the agreement
  `2^-(p ∸ (d+1))` on the inner disk (the precision pays one bit per coefficient);
* `coefficients_of_disk`: an agreement `2^-k` on the inner disk gives the table at precision `k`;
* `local_transfer`: the table of the long window `M+K` at the current center, at precision `p`,
  gives the table of the short window `M` at the next center, at precision `k`.

In `local_transfer` the quadrature and the germ at the next center are separate objects (stage
datum `y'`, degree `d'`, germ `C'`). They are tied to the current ones by two explicit overlap
hypotheses with outward error `2^-(k+2)` on the inner disk about the next center
(`chartOverlap`): one for the Taylor polynomials of the short window, one for the germs. The
remaining hypotheses are those of `FinitePolePilotDisk.disk_agreement_at` at target accuracy
`k+2` and disk precision `p ∸ (d+1)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianBivariatePowerExpansion (evaluate_power_sum)
open GaussianCoefficientL1 (subCoefficients subst_subCoefficients)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFubini (column subst_column)
open GaussianRationalHorner (canonical evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub_canonical)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotDisk (innerAgreement subst_innerAgreement inner_at initial_circle disk_agreement_at)
open FinitePolePilotTail (argumentFloor subst_argumentFloor)
open PrimeRemainderCauchyPolynomialDifference (difference_length difference_coefficient difference_evaluation)
open PrimeRemainderCauchyScaledCircle (unitCircle evaluatedCircle coefficient_bound)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients subst_canonicalCoefficients defectCircle subst_defectCircle)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length coefficient_at subst_buffer)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open PrimeRemainderTwoRadiusChain (clock subst_clock)
open PrimeRemainderTwoRadiusPropagation (inputPrecision subst_inputPrecision)
open PrimeRemainderTwoRadiusSum (growingRows growing_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bounded table of coefficient comparisons of the window `N` at stage datum `y` with the
germ `C`, at degree `d` and precision `p`. -/
def coefficientRows (weight argument : PTm 2) (N d y C p : PTm n) : Fm PTm n := .all
  (lt (var 0) (succ (Syn.shift d)) ⟶
    distanceBounded (column (matrix weight argument) (var 0) (Syn.shift N) (Syn.shift y))
      (coefficient (Syn.shift C) (Syn.shift d) (var 0)) (unit (num 3*var 0)) (unit (Syn.shift p)))
ipra_subst coefficientRows [Syn.shift_subst,Syn.subst_shift]

theorem rows_at (weight argument : PTm 2) (N d y C p j : PTm n)
    (h : Γ ⊢[PRAAx] coefficientRows weight argument N d y C p) (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] distanceBounded (column (matrix weight argument) j N y) (coefficient C d j)
      (unit (num 3*j)) (unit p) := by
  ipra_elim h at j with [hj] using [coefficientRows]

private theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) := le_of_eq_add (d := num 7) (by ipra_ring)

private theorem eight_power (j : PTm n) : Γ ⊢[PRAAx] pw (num 8) j ≐ unit (num 3*j) := by
  have four : Γ ⊢[PRAAx] pw two two ≐ num 4 := (Common.pw_two two).eqTrans (by ipra_ring)
  have eight : Γ ⊢[PRAAx] pw two (num 3) ≐ num 8 :=
    (pw_succ two two).eqTrans ((congrMul four (.eqRefl two)).eqTrans (by ipra_ring))
  exact (congrAp2 powF (.eqRefl _) eight.eqSymm).eqTrans (pw_pow two (num 3) j)

/-! ### From the coefficient table to the inner disk -/

private theorem expansion_term (weight argument : PTm 2) (N d y C p z j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (hz : Γ ⊢[PRAAx] bounded z one (num 8))
    (o : Γ ⊢[PRAAx] distanceBounded (column (matrix weight argument) j N y) (coefficient C d j)
      (unit (num 3*j)) (unit p)) :
    Γ ⊢[PRAAx] bounded (inst2 termBody j (GaussianRationalPowerExpansion.data
      (subCoefficients (buffer weight argument d N y) C (succ d)) d z)) (unit j) (unit p) := by
  let F := buffer weight argument d N y
  let E := subCoefficients F C (succ d)
  have read : Γ ⊢[PRAAx] GaussianRationalMetric.qsub (column (matrix weight argument) j N y) (coefficient C d j) ≐
      coefficient E d j :=
    (qsub_congr (coefficient_at weight argument d N y j hj).eqSymm (.eqRefl _)).eqTrans
      (difference_coefficient F C d j).eqSymm
  have cj : Γ ⊢[PRAAx] bounded (coefficient E d j) (unit (num 3*j)) (unit p) :=
    bound_congr read (.eqRefl _) (.eqRefl _) o
  have pj := GaussianRationalReciprocal.bounded_power z one (num 8) j eight_positive hz
  have hden := GaussianPolynomialPerturbation.power_positive (Γ := Γ) (num 8) j eight_positive
  have prod := bounded_product _ _ (unit (num 3*j)) (unit p) (pw one j) (pw (num 8) j) (unit_positive p) hden cj pj
  have pay : Γ ⊢[PRAAx] le (unit (num 3*j)*pw one j*unit p) (unit j*(unit p*pw (num 8) j)) :=
    le_congr ((show Γ ⊢[PRAAx] one*(unit p*unit (num 3*j)) ≐ unit (num 3*j)*one*unit p by ipra_ring).eqTrans
        (congrMul (congrMul (.eqRefl _) (Order.pw_one_base j).eqSymm) (.eqRefl _)))
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) (eight_power j).eqSymm))
      (mul_le_mul_right (unit p*unit (num 3*j)) (unit_positive j))
  exact bound_congr (term_body_at E d z j).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ (unit_positive p) hden)
      (unit_positive p) pay prod)

private theorem disk_point (weight argument : PTm 2) (N d y C p u : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hp : Γ ⊢[PRAAx] le (succ d) p)
    (obs : Γ ⊢[PRAAx] coefficientRows weight argument N d y C p) (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (buffer weight argument d N y) (qmul (radiusPoint one (num 8)) u))
      (evaluate C (qmul (radiusPoint one (num 8)) u)) one (unit (monus p (succ d))) := by
  let F := buffer weight argument d N y
  let E := subCoefficients F C (succ d)
  let z := qmul (radiusPoint one (num 8)) u
  have hz : Γ ⊢[PRAAx] bounded z one (num 8) :=
    bound_congr (.eqRefl _) (Common.mul_one_right one) (.eqRefl _)
      (bounded_product_one_right eight_positive (radius_bounded one (num 8) eight_positive) hu)
  have rows : Γ ⊢[PRAAx] growingRows termBody (succ d) (GaussianRationalPowerExpansion.data E d z) p := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt (var 0) (succ (Syn.shift d)) := Prf.hyp0
    have hz' : Δ ⊢[PRAAx] bounded (Syn.shift z) one (num 8) := by
      simpa [Δ,Fm.shift,Syn.shift,one] using hz.shift.wk
    have o := obs.allOpen.wk.impE hj
    have term := expansion_term weight argument (Syn.shift N) (Syn.shift d) (Syn.shift y) (Syn.shift C) (Syn.shift p)
      (Syn.shift z) (var 0) hj hz' o
    simpa [Δ,E,F,Syn.shift,GaussianRationalPowerExpansion.subst_data,subst_subCoefficients,subst_buffer] using term
  have total := growing_sum termBody (succ d) (GaussianRationalPowerExpansion.data E d z) p rows
  have value := evaluate_power_sum (Γ := Γ) E d z (difference_length F C d)
  have diffv := difference_evaluation (Γ := Γ) F C d z (buffer_length weight argument d N y) hC
  have pay : Γ ⊢[PRAAx] le (unit (succ d)*unit (monus p (succ d))) (one*unit p) :=
    le_of_eq_add (d := zero) ((one_mul _).eqTrans ((congrAp2 powF (eq_add_of_le hp) (.eqRefl two)).eqTrans
      ((pw_add two (succ d) (monus p (succ d))).eqTrans (add_zero _).eqSymm)))
  exact bound_congr (value.eqSymm.eqTrans diffv) (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (unit_positive p) (unit_positive _) pay total)

/-- The coefficient table at precision `p ≥ d+1` gives the agreement `2^-(p ∸ (d+1))` on the
inner disk. -/
theorem disk_of_coefficients (weight argument : PTm 2) (N d y C p : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hp : Γ ⊢[PRAAx] le (succ d) p)
    (obs : Γ ⊢[PRAAx] coefficientRows weight argument N d y C p) :
    Γ ⊢[PRAAx] innerAgreement (buffer weight argument d N y) C (monus p (succ d)) := by
  unfold innerAgreement
  ipra_enter [hu] with [hC,hp,obs] using [subst_length,subst_coefficientRows,subst_buffer,subst_radiusPoint,subst_unit]
  exact disk_point weight argument _ _ _ _ _ (var 0) hC hp obs hu

/-! ### From the inner disk to the coefficient table -/

private theorem difference_circle (F C d t A B : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ d)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (h : Γ ⊢[PRAAx] defectCircle F C t A B) :
    Γ ⊢[PRAAx] evaluatedCircle (subCoefficients F C (succ d)) t A B := by
  ipra_enter [hin] with [df := hF, dc := hC]
  let z : PTm (n+1) := var 0
  let Δ := unitCircle z :: Γ.map Fm.shift
  let U := Syn.shift F
  let V := Syn.shift C
  let D := Syn.shift d
  let w := qmul (Syn.shift t) z
  let A' := Syn.shift A
  let B' := Syn.shift B
  have hdist : Δ ⊢[PRAAx] distanceBounded (evaluate U w) (evaluate V w) A' B' :=
    h.allOpen.wk.impE Prf.hyp0
  have cap : Δ ⊢[PRAAx] bounded (evaluate (subCoefficients U V (succ D)) w) A' B' :=
    bound_congr (difference_evaluation U V D w df dc).eqSymm (.eqRefl _) (.eqRefl _) hdist
  simpa only [Δ,z,U,V,D,w,A',B',Syn.shift,GaussianCoefficientL1.subst_subCoefficients,PTm.subst_succ] using cap

private theorem cauchy_row (weight argument : PTm 2) (N d y C k j : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hj : Γ ⊢[PRAAx] lt j (succ d))
    (small : Γ ⊢[PRAAx] defectCircle (buffer weight argument d N y) C (radiusPoint one (num 8)) one (unit k)) :
    Γ ⊢[PRAAx] distanceBounded (column (matrix weight argument) j N y) (coefficient C d j)
      (unit (num 3*j)) (unit k) := by
  let F := buffer weight argument d N y
  let E := subCoefficients F C (succ d)
  have hF := buffer_length (Γ := Γ) weight argument d N y
  have dRead := difference_coefficient (Γ := Γ) F C d j
  have can := GaussianRationalHorner.canonical_congr dRead (qsub_canonical (coefficient F d j) (coefficient C d j))
  have inside := coefficient_bound E d j one (num 8) one (unit k) (difference_length F C d) hj can
    (le_refl one) eight_positive (unit_positive k) (difference_circle F C d _ _ _ hF hC small)
  have result : Γ ⊢[PRAAx] distanceBounded (coefficient F d j) (coefficient C d j) (unit (num 3*j)) (unit k) :=
    bound_congr dRead ((Common.mul_one_right _).eqTrans (eight_power j))
      ((congrMul (Order.pw_one_base j) (.eqRefl _)).eqTrans (one_mul _)) inside
  exact distance_congr (coefficient_at weight argument d N y j hj) (.eqRefl _) (.eqRefl _) (.eqRefl _) result

/-- An agreement `2^-k` on the inner disk gives the coefficient table at precision `k`. -/
theorem coefficients_of_disk (weight argument : PTm 2) (N d y C k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] innerAgreement (buffer weight argument d N y) C k) :
    Γ ⊢[PRAAx] coefficientRows weight argument N d y C k := by
  have small := initial_circle (buffer weight argument d N y) C k h
  unfold coefficientRows
  ipra_enter [hj] with [hC,small] using [subst_length,subst_defectCircle,subst_buffer,subst_radiusPoint,subst_unit]
  exact cauchy_row weight argument _ _ _ _ _ (var 0) hC hj small

/-! ### Change of center -/

/-- The polynomial `New` in the coordinate of the next center agrees with the polynomial `Old`
in the coordinate of the current center within `2^-e` on the inner disk about the next center:
`|New(v/8) - Old((4+v)/8)| ≤ 2^-e` for `|v| ≤ 1`. -/
def chartOverlap (New Old e : PTm n) : Fm PTm n := .all
  (bounded (var 0) one one ⟶
    distanceBounded (evaluate (Syn.shift New) (qmul (radiusPoint one (num 8)) (var 0)))
      (evaluate (Syn.shift Old) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) (var 0))))
      one (unit (Syn.shift e)))
ipra_subst chartOverlap [Syn.shift_subst,Syn.subst_shift]

theorem overlap_at (New Old e v : PTm n) (h : Γ ⊢[PRAAx] chartOverlap New Old e)
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate New (qmul (radiusPoint one (num 8)) v))
      (evaluate Old (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit e) := by
  ipra_elim h at v with [hv] using [chartOverlap]

private theorem next_point (weight argument : PTm 2) (M K d y C B P1 d' y' C' k v : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (M+K) y) (ha : Γ ⊢[PRAAx] positiveTerms argument (M+K) y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer weight argument d (M+K) y) C P1)
    (ovF : Γ ⊢[PRAAx] chartOverlap (buffer weight argument d' M y') (buffer weight argument d M y) (k+two))
    (ovC : Γ ⊢[PRAAx] chartOverlap C' C (k+two))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    let Mo := num 3*(B+one)
    let q := inputPrecision Mo (clock Mo (k+two) (num 8))
    let t := q+binaryLength (two*(two*(B+one)))+one
    (Γ ⊢[PRAAx] argumentFloor argument M K y (num 32*t)) →
    (Γ ⊢[PRAAx] le (two*t) (succ d)) →
    (Γ ⊢[PRAAx] le (num 4*succ d) P1) →
    (Γ ⊢[PRAAx] le (succ q) P1) →
    (Γ ⊢[PRAAx] distanceBounded (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
      (evaluate C' (qmul (radiusPoint one (num 8)) v)) one (unit k)) := by
  intro Mo q t floor hdeg hpay hprec
  have hpos := unit_positive (Γ := Γ) (k+two)
  have near := disk_agreement_at weight argument M K d y C B P1 (k+two) v hw ha hC hcan germ initial hv
    floor hdeg hpay hprec
  have a := overlap_at _ _ (k+two) v ovF hv
  have b := distance_symmetric _ _ _ _ hpos (overlap_at C' C (k+two) v ovC hv)
  have first := distance_triangle_same _ _ _ one one (unit (k+two)) hpos a near
  have second := distance_triangle_same _ _ _ (one+one) one (unit (k+two)) hpos first b
  have e : Γ ⊢[PRAAx] unit (k+two) ≐ unit k*(two*two) :=
    (pw_add two k two).eqTrans (congrMul (.eqRefl _) (Common.pw_two two))
  have pay : Γ ⊢[PRAAx] le ((one+one+one)*unit k) (one*unit (k+two)) :=
    le_of_eq_add (d := unit k) ((congrMul (.eqRefl one) e).eqTrans (by ipra_ring))
  exact bounded_radius_mono _ _ _ _ _ hpos (unit_positive k) pay second

/-- The local transfer law. The coefficient table of the long window `M+K` at the current
center (stage datum `y`, degree `d`, germ `C` with cap `B` on the disk of radius four), at
precision `p`, gives the coefficient table of the short window `M` at the next center (stage
datum `y'`, degree `d'`, germ `C'`), at precision `k`. -/
theorem local_transfer (weight argument : PTm 2) (M K d y C B p d' y' C' k : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (M+K) y) (ha : Γ ⊢[PRAAx] positiveTerms argument (M+K) y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (hC' : Γ ⊢[PRAAx] length C' ≐ succ d')
    (ovF : Γ ⊢[PRAAx] chartOverlap (buffer weight argument d' M y') (buffer weight argument d M y) (k+two))
    (ovC : Γ ⊢[PRAAx] chartOverlap C' C (k+two))
    (hp : Γ ⊢[PRAAx] le (succ d) p)
    (obs : Γ ⊢[PRAAx] coefficientRows weight argument (M+K) d y C p) :
    let Mo := num 3*(B+one)
    let q := inputPrecision Mo (clock Mo (k+two) (num 8))
    let t := q+binaryLength (two*(two*(B+one)))+one
    (Γ ⊢[PRAAx] argumentFloor argument M K y (num 32*t)) →
    (Γ ⊢[PRAAx] le (two*t) (succ d)) →
    (Γ ⊢[PRAAx] le (num 4*succ d) (monus p (succ d))) →
    (Γ ⊢[PRAAx] le (succ q) (monus p (succ d))) →
    (Γ ⊢[PRAAx] coefficientRows weight argument M d' y' C' k) := by
  intro Mo q t floor hdeg hpay hprec
  have initial := disk_of_coefficients weight argument (M+K) d y C p hC hp obs
  have next : Γ ⊢[PRAAx] innerAgreement (buffer weight argument d' M y') C' k := by
    unfold innerAgreement
    ipra_enter [hv] with [hw,ha,hC,hcan,germ,initial,ovF,ovC,floor,hdeg,hpay,hprec] using [subst_positiveTerms,
      subst_length,subst_canonicalCoefficients,subst_diskCap,subst_innerAgreement,subst_argumentFloor,
      subst_chartOverlap,subst_buffer,subst_radiusPoint,subst_unit,subst_inputPrecision,subst_clock,
      subst_binaryLength,Mo,q,t]
    exact next_point weight argument _ _ _ _ _ (Syn.shift B) _ _ _ _ (Syn.shift k) (var 0) hw ha hC hcan germ initial
      ovF ovC hv floor hdeg hpay hprec
  exact coefficients_of_disk weight argument M d' y' C' k hC' next

#print axioms disk_of_coefficients
#print axioms coefficients_of_disk
#print axioms local_transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotTransfer
