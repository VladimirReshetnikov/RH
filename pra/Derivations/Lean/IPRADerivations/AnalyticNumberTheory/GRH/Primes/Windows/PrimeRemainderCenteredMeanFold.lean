import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenteredTransform
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealMean
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaPrimitivePascal
import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.GaussianRationalDeflationError
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalReconstruction

/-! Distribute the original centered quotient over the actual mean and
center columns. Only the single totient normalization and one constant
correction remain outside the same-order finite character fold. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredMeanFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianNameArithmetic (sum_difference)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDeflationError (qsub_zero_zero)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative swap_last)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qsub_congr reverse_difference)
open GaussianReciprocalHorner (qadd_commutative)
open GeneratedExponentTables (count)
open PrimeRemainderCenteredTransform (constant_at_positive_node rateAt transform subst_transform)
open PrimeRemainderRealMeanRows (parameters)
open PrimeRemainderTwistOrdinal (table)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem quotient_add (a b t : PTm n) :
    Γ ⊢[PRAAx] quotient (qadd a b) t ≐ qadd (quotient a t) (quotient b t) :=
  let v := reciprocal t
  (qmul_commutative (qadd a b) v).eqTrans ((qmul_add v a b).eqTrans
    (qadd_congr (qmul_commutative v a) (qmul_commutative v b)))

private theorem subtract_pairs (a b c d : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub a b) (qsub c d) ≐ qsub (qsub a c) (qsub b d) :=
  (qadd_congr (.eqRefl (qsub a b)) (reverse_difference c d).eqSymm).eqTrans
    ((sum_difference a b d c).eqSymm.eqTrans
      ((qsub_congr (.eqRefl _) (qadd_commutative b c)).eqTrans
        ((sum_difference a c d b).eqTrans (qadd_congr (.eqRefl _) (reverse_difference b d)))))

theorem transform_add (a b c d t : PTm n) :
    Γ ⊢[PRAAx] transform (qadd a b) (qadd c d) t ≐ qadd (transform a c t) (transform b d t) := by
  let u := qadd qone t
  let A := quotient a u
  let B := quotient b u
  change Γ ⊢[PRAAx] qmul (qsub (quotient (qadd a b) u) (qadd c d)) (reciprocal t) ≐ _
  exact (qmul_congr ((qsub_congr (quotient_add a b u) (.eqRefl _)).eqTrans
    (sum_difference A c B d)) (.eqRefl _)).eqTrans (quotient_add (qsub A c) (qsub B d) t)

theorem transform_sub (a b c d t : PTm n) :
    Γ ⊢[PRAAx] transform (qsub a b) (qsub c d) t ≐ qsub (transform a c t) (transform b d t) := by
  let u := reciprocal (qadd qone t)
  change Γ ⊢[PRAAx] qmul (qsub (qmul (qsub a b) u) (qsub c d)) (reciprocal t) ≐ _
  exact (qmul_congr ((qsub_congr (right_product_difference a b u) (.eqRefl _)).eqTrans
    (subtract_pairs (qmul a u) (qmul b u) c d)) (.eqRefl _)).eqTrans
    (right_product_difference _ _ (reciprocal t))

theorem transform_quotient (a b m t : PTm n) :
    Γ ⊢[PRAAx] transform (quotient a m) (quotient b m) t ≐ quotient (transform a b t) m := by
  let u := reciprocal (qadd qone t)
  let v := reciprocal m
  change Γ ⊢[PRAAx] qmul (qsub (qmul (qmul a v) u) (qmul b v)) (reciprocal t) ≐ _
  exact (qmul_congr ((qsub_congr (swap_last a v u) (.eqRefl _)).eqTrans
    (right_product_difference (qmul a u) b v).eqSymm) (.eqRefl _)).eqTrans
    (swap_last (qsub (qmul a u) b) v (reciprocal t))

private theorem transform_zero (t : PTm n) : Γ ⊢[PRAAx] transform qzero qzero t ≐ qzero :=
  (qmul_congr ((qsub_congr (qmul_zero_left _) (.eqRefl _)).eqTrans qsub_zero_zero)
    (.eqRefl _)).eqTrans (qmul_zero_left _)

def pairedBody (f g : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  transform (inst2 f (var 0) (fstT x)) (inst2 g (var 0) (sndT x)) (sndT (var 1))

private theorem transform_congr {a a' b b' t t' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] transform a b t ≐ transform a' b' t' := by
  ipra_congr (transform (var 0) (var 1) (var 2) : PTm 3) with [ha,hb,ht] using [subst_transform]

private theorem body_at (f g : PTm 2) (i x y t : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairedBody f g) i (pairT (pairT x y) t) ≐
      transform (inst2 f i x) (inst2 g i y) t := by
  let p := pairT (pairT x y) t
  have first : Γ ⊢[PRAAx] fstT p ≐ pairT x y := fst_pair _ _
  change Γ ⊢[PRAAx] Syn.subst ![i,p] (pairedBody f g) ≐ transform (inst2 f i x) (inst2 g i y) t
  simp only [pairedBody,subst_transform,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact transform_congr (congrInst2 f (.eqRefl i) ((congrFst first).eqTrans (fst_pair x y)))
    (congrInst2 g (.eqRefl i) ((congrSnd first).eqTrans (snd_pair x y))) (snd_pair _ _)

private def sumLaw (f g : PTm 2) (N x y t : PTm n) : Fm PTm n :=
  transform (sum f N x) (sum g N y) t ≐ sum (pairedBody f g) N (pairT (pairT x y) t)

ipra_subst sumLaw

private theorem sum_base (f g : PTm 2) (x y t : PTm n) :
    Γ ⊢[PRAAx] sumLaw f g zero x y t := by
  let z := pairT (pairT x y) t
  unfold sumLaw
  exact (transform_congr (GaussianRationalFiniteSum.sum_zero f x) (GaussianRationalFiniteSum.sum_zero g y) (.eqRefl t)).eqTrans
    ((transform_zero t).eqTrans (GaussianRationalFiniteSum.sum_zero (pairedBody f g) z).eqSymm)

private theorem sum_step (f g : PTm 2) (N x y t : PTm n) (h : Γ ⊢[PRAAx] sumLaw f g N x y t) :
    Γ ⊢[PRAAx] sumLaw f g (succ N) x y t := by
  let z := pairT (pairT x y) t
  let paired := pairedBody f g
  let lhs := transform (sum f N x) (sum g N y) t
  let cell := transform (inst2 f N x) (inst2 g N y) t
  have ih : Γ ⊢[PRAAx] lhs ≐ sum paired N z := h
  have split := transform_congr (Γ := Γ) (GaussianRationalFiniteSum.sum_succ f N x) (GaussianRationalFiniteSum.sum_succ g N y) (.eqRefl t)
  have distributed : Γ ⊢[PRAAx]
      transform (qadd (sum f N x) (inst2 f N x)) (qadd (sum g N y) (inst2 g N y)) t ≐ qadd lhs cell :=
    transform_add (sum f N x) (inst2 f N x) (sum g N y) (inst2 g N y) t
  have folded : Γ ⊢[PRAAx] qadd lhs cell ≐ sum paired (succ N) z :=
    (qadd_congr ih (body_at f g N x y t).eqSymm).eqTrans (GaussianRationalFiniteSum.sum_succ paired N z).eqSymm
  show Γ ⊢[PRAAx] transform (sum f (succ N) x) (sum g (succ N) y) t ≐ sum paired (succ N) z
  exact (split.eqTrans distributed).eqTrans folded

theorem transform_sum (f g : PTm 2) (N x y t : PTm n) :
    Γ ⊢[PRAAx] transform (sum f N x) (sum g N y) t ≐ sum (pairedBody f g) N (pairT (pairT x y) t) := by
  have all : Γ ⊢[PRAAx] .all (sumLaw f g (var 0) (Syn.shift x) (Syn.shift y) (Syn.shift t)) := by
    ipra_qfind [subst_sumLaw]
    · exact sum_base f g x y t
    · exact sum_step f g (var 0) (Syn.shift x) (Syn.shift y) (Syn.shift t) Prf.hyp0
  change Γ ⊢[PRAAx] sumLaw f g N x y t
  simpa only [subst_sumLaw,Syn.subst_var,Matrix.cons_val_zero,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N

/-- The literal transformed row fold, paired in the original augmented
ordinal order and using the original progression, report and center clocks. -/
def transformedRows (s u k q d J a g : PTm n) : PTm n :=
  let mean := parameters s u q d J (pw a (num 3)) g
  let center := pairT (pairT q d) (pairT (pairT J k) (table q d))
  sum (pairedBody PrimeRemainderRealMeanRows.rowBody PrimeRemainderCenterObservation.rowBody)
    (succ (count q)) (pairT (pairT mean center) (rateAt a g))

theorem original_mean_transform (s u k q d J a g : PTm n) :
    Γ ⊢[PRAAx] transform (PrimeRemainderRealMean.observation s u q d J (pw a (num 3)) g)
      (PrimeRemainderCenterObservation.center k q d J (table q d)) (rateAt a g) ≐
      quotient (qsub (transformedRows s u k q d J a g) (transform qone qone (rateAt a g)))
        (naturalPoint (phi q)) := by
  let t := rateAt a g
  let x := parameters s u q d J (pw a (num 3)) g
  let y := pairT (pairT q d) (pairT (pairT J k) (table q d))
  let F := PrimeRemainderRealMeanRows.rowBody
  let G := PrimeRemainderCenterObservation.rowBody
  let N := succ (count q)
  let m := naturalPoint (phi q)
  exact (transform_quotient (qsub (sum F N x) qone) (qsub (sum G N y) qone) m t).eqTrans
    ((qmul_congr (transform_sub (sum F N x) qone (sum G N y) qone t) (.eqRefl _)).eqTrans
      (qmul_congr (qsub_congr (transform_sum F G N x y t) (.eqRefl _)) (.eqRefl _)))

/-- Exact original centered value as the normalized character-first
transform plus the explicit correction from the common constant. -/
theorem original_mean_transform_at_node (s u k q d J a g : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) :
    Γ ⊢[PRAAx] transform (PrimeRemainderRealMean.observation s u q d J (pw a (num 3)) g)
      (PrimeRemainderCenterObservation.center k q d J (table q d)) (rateAt a g) ≐
      quotient (qadd (transformedRows s u k q d J a g) (reciprocal (qadd qone (rateAt a g))))
        (naturalPoint (phi q)) := by
  let t := rateAt a g
  let v := reciprocal (qadd qone t)
  let rows := transformedRows s u k q d J a g
  have fix : Γ ⊢[PRAAx] qsub rows (qsub qzero v) ≐ qadd rows v :=
    qadd_congr (.eqRefl rows) ((reverse_difference qzero v).eqSymm.eqTrans
      (GaussianRationalReconstruction.qsub_zero_right v (GaussianRationalReciprocal.reciprocal_canonical _)))
  exact (original_mean_transform s u k q d J a g).eqTrans
    (qmul_congr ((qsub_congr (.eqRefl rows) (constant_at_positive_node a g ha hg)).eqTrans fix) (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredMeanFold
