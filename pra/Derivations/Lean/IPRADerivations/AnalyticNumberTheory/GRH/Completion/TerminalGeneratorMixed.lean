import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceEvaluation

/-! A mixed trace packet stores images of d·v, for a positive integer
d. Dividing the measured trace error by d never increases it. Thus
the recovered Horner program approximates v at any root sample assigned
the same embedding label as the generator image. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (oneCode normSq_one)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalFiniteSum (sum_multiply)
open GaussianRationalHorner
  (ofGaussian ofGaussian_represents qmul qmul_canonical qmul_represents canonical_unique represents_congr)
open GaussianRationalMetric (distanceBounded bounded bounded_of_cleared)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalRowElimination (rowDot dot_body_at)
open GaussianRationalRowIndependence (transpose_lookup)
open GaussianRationalSeparatedDeflation (separation)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootAlgebra (equal_of_values re_mul im_mul re_one im_one)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TerminalGeneratorCoefficients (expected fits)
open TerminalGeneratorHankel (images close)
open TerminalGeneratorRank (denominator certified)
open TerminalGeneratorReadback (charge nearby)
open TerminalTraceEvaluation (sample)
open TerminalTraceGenerator (powers labels traces regular element label_at)
open TerminalTraceRecovery (signed at_polynomial)
open TerminalTraceSamples (total body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (d : PTm n) := ofGaussian oneCode d
def imageBody : PTm 2 := qmul (factor (fstT (var 1))) (entry (sndT (var 1)) (var 0))
def targets (U m : PTm n) := sequence imageBody m U

def mixed (A U m D : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  distanceBounded (total (labels (Syn.shift A) (Syn.shift U) (Syn.shift m)) (Syn.shift m) (var 0))
    (TerminalTraceClock.observed (traces (Syn.shift A) (Syn.shift U) (Syn.shift m)) (var 0)) one
    (Syn.shift D))

ipra_subst factor
ipra_subst targets
ipra_subst mixed [Syn.subst_shift,Syn.shift_subst]

theorem image (U m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (targets U m) j ≐ qmul (factor (fstT U)) (entry (sndT U) j) := by
  refine (sequence_decode imageBody (x := U) hj).eqTrans ?_
  ipra_eval [imageBody]

theorem unit (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (factor d) one one := by
  refine bounded_of_cleared _ _ _ _ _ hd (le_refl one) (ofGaussian_represents _ _ hd) ?_
  exact mul_le_mul_left _ (le_congr normSq_one.eqSymm (.eqRefl _) (Common.one_le_mul _ _ hd hd))

theorem divide (d : PTm n) (a : ZT n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] qmul (factor d) (embed (normalize a one)) ≐ embed (normalize a d) := by
  refine canonical_unique _ _ _ _ (qmul_canonical _ _) (embed_canonical _) hd ?_
    (embed_from_representation _ _ _ (normalize_preserves_value a d hd))
  refine represents_congr (.eqRefl _) ?_ (Common.mul_one_right _)
    (qmul_represents _ _ _ _ _ _ hd (le_refl one) (ofGaussian_represents _ _ hd)
      (embed_from_representation _ _ _ (normalize_preserves_value a one (le_refl one))))
  apply equal_of_values <;> simp only [re_mul,im_mul,re_one,im_one] <;> ring

private theorem labelled (A U m i j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] inst2 TerminalTraceSamples.body j (pairT (labels A U m) i) ≐
      qmul (power (entry A j) i) (entry (sndT U) j) := by
  refine (body_at _ _ _).eqTrans ?_
  ipra_rw [label_at A U m j hj] using [TerminalTraceSamples.subst_term]
  unfold TerminalTraceSamples.term
  ipra_rw [fst_pair (entry A j) (entry (sndT U) j),snd_pair (entry A j) (entry (sndT U) j)]

theorem moments (A U m i : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
      expected A (targets U m) m i ≐ qmul (factor (fstT U)) (total (labels A U m) m i) := by
  refine Prf.eqTrans ?_ (sum_multiply TerminalTraceSamples.body _ _ _)
  unfold expected rowDot
  ipra_qsum_congr [hj] with [ha,hi]
  ipra_scope j sh Δ shifting [A,U,m,i]
  have x := (transpose_lookup (W A' m') m' m' i' j hi hj).eqTrans
    ((W_lookup _ _ _ _ hj hi).eqTrans (weight_upper _ _ _ (lt_congr (.eqRefl _) ha.eqSymm hj)))
  have y := image U' m' j hj
  have r := qmul_congr (.eqRefl (factor (fstT U'))) (labelled A' U' m' i' j hj)
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr x y).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans ((qmul_associative _ _ _).eqTrans r.eqSymm))))

theorem resolved (A U m D : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hd : Γ ⊢[PRAAx] le one (fstT U)) (hD : Γ ⊢[PRAAx] le one D)
    (rank : Γ ⊢[PRAAx] regular A m) (h : Γ ⊢[PRAAx] mixed A U m D) :
    Γ ⊢[PRAAx] fits A (element A m U) (targets U m) m D := by
  unfold fits
  ipra_enter [hi] with [ha,hd,hD,rank,h]
  ipra_scope i sh Δ shifting [A,U,m]
  ipra_specialize h at i as b with [hi] using [mixed]
  have t := bounded_product_one_left hD (unit _ hd) (distance_symmetric _ _ _ _ hD b)
  have l := (at_polynomial (powers A' m') (traces A' U' m') (fstT U') m' i rank hi).eqTrans
    (divide _ (signed (traces A' U' m') i) hd).eqSymm
  exact distance_congr l.eqSymm (moments A' U' m' i ha hi).eqSymm (one_mul one) (.eqRefl _)
    (bound_congr (multiplication_difference _ _ _).eqSymm (.eqRefl _) (.eqRefl _) t)

theorem at_sample (A U m H Q B D i z R : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hH : Γ ⊢[PRAAx] le one H) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images A m H) (sep : Γ ⊢[PRAAx] separation A Q)
    (pay : Γ ⊢[PRAAx] le (denominator m H Q) D) (ok : Γ ⊢[PRAAx] close A m D)
    (hd : Γ ⊢[PRAAx] le one (fstT U)) (hv : Γ ⊢[PRAAx] images (targets U m) m B)
    (f : Γ ⊢[PRAAx] mixed A U m D) (hi : Γ ⊢[PRAAx] lt i m)
    (hR : Γ ⊢[PRAAx] le one R) (hr : Γ ⊢[PRAAx] le R D)
    (near : Γ ⊢[PRAAx] distanceBounded z (entry A i) one R) :
    Γ ⊢[PRAAx] distanceBounded (sample A m U z) (entry (targets U m) i) (charge m H Q B) R := by
  have rank := certified _ _ _ _ _ ha hH hQ h sep pay ok
  exact nearby _ _ _ _ _ _ _ _ _ _ _ ha hH hQ h sep pay ok hv
    (resolved _ _ _ _ ha hd (le_trans hR hr) rank f) hi hR hr near

#print axioms moments
#print axioms resolved
#print axioms at_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorMixed
