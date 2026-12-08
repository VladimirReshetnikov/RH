import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenteredTransform
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealMean
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Distribute the original centered quotient over the actual mean and
center columns. Only the single totient normalization and one constant
correction remain outside the same-order finite character fold. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredMeanFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GeneratedExponentTables (count)
open PrimeRemainderCenteredTransform (constant_at_positive_node rateAt transform subst_transform)
open PrimeRemainderRealMeanRows (parameters)
open PrimeRemainderTwistOrdinal (table)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transform_add (a b c d t : PTm n) :
    Γ ⊢[PRAAx] transform (qadd a b) (qadd c d) t ≐ qadd (transform a c t) (transform b d t) := by
  ipra_gauss_eq

theorem transform_sub (a b c d t : PTm n) :
    Γ ⊢[PRAAx] transform (qsub a b) (qsub c d) t ≐ qsub (transform a c t) (transform b d t) := by
  ipra_gauss_eq

theorem transform_quotient (a b m t : PTm n) :
    Γ ⊢[PRAAx] transform (quotient a m) (quotient b m) t ≐ quotient (transform a b t) m := by
  ipra_gauss_eq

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
  unfold sumLaw
  ipra_rw [GaussianRationalFiniteSum.sum_zero f x, GaussianRationalFiniteSum.sum_zero g y,
    GaussianRationalFiniteSum.sum_zero (pairedBody f g) (pairT (pairT x y) t)]
  ipra_gauss_eq

private theorem sum_step (f g : PTm 2) (N x y t : PTm n) (h : Γ ⊢[PRAAx] sumLaw f g N x y t) :
    Γ ⊢[PRAAx] sumLaw f g (succ N) x y t :=
  (transform_congr (GaussianRationalFiniteSum.sum_succ f N x)
    (GaussianRationalFiniteSum.sum_succ g N y) (.eqRefl t)).eqTrans
    ((transform_add _ _ _ _ t).eqTrans
      ((qadd_congr h (body_at f g N x y t).eqSymm).eqTrans
        (GaussianRationalFiniteSum.sum_succ (pairedBody f g) N (pairT (pairT x y) t)).eqSymm))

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
  exact (transform_quotient (qsub (sum F N x) qone) (qsub (sum G N y) qone) (naturalPoint (phi q)) t).eqTrans
    ((qmul_congr (transform_sub (sum F N x) qone (sum G N y) qone t) (.eqRefl _)).eqTrans
      (qmul_congr (qsub_congr (transform_sum F G N x y t) (.eqRefl _)) (.eqRefl _)))

/-- Exact original centered value as the normalized character-first
transform plus the explicit correction from the common constant. -/
theorem original_mean_transform_at_node (s u k q d J a g : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) :
    Γ ⊢[PRAAx] transform (PrimeRemainderRealMean.observation s u q d J (pw a (num 3)) g)
      (PrimeRemainderCenterObservation.center k q d J (table q d)) (rateAt a g) ≐
      quotient (qadd (transformedRows s u k q d J a g) (reciprocal (qadd qone (rateAt a g))))
        (naturalPoint (phi q)) :=
  (original_mean_transform s u k q d J a g).eqTrans
    (by ipra_gauss_eq with [constant_at_positive_node a g ha hg])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredMeanFold
