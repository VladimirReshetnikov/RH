import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLocalMeshNamedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalLocalCenter
import IPRADerivations.Core.BinderTactics

/-! Exact regrouping of centered fine-node observations into the
normalized augmented mean and its positive constant correction. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeanAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDeterminantSignTransport (negative_involution)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianFastValueCut (difference_identity)
open GaussianNameArithmetic (sum_difference)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalMetric (qnegative qnegative_canonical qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal reciprocal_canonical)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr qmul_zero_left qzero_add)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderCenteredTransform (transform constant_at_positive_node)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement mesh_base_positive mesh_increment_positive physical_point_at_ratio)
open PrimeRemainderPhysicalLocalTail (physicalPoint)
open PrimeRemainderRationalLocalCenter (cubicNumerator physical_center numerator_positive)
open PrimeRemainderSignedLocalMean (meanFactor meanCorrection)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem right_product_sum (x y s : PTm n) :
    Γ ⊢[PRAAx] qmul (qadd x y) s ≐ qadd (qmul x s) (qmul y s) :=
  (qmul_commutative (qadd x y) s).eqTrans ((qmul_add s x y).eqTrans
    (qadd_congr (qmul_commutative s x) (qmul_commutative s y)))

theorem transform_add (x y c e t : PTm n) :
    Γ ⊢[PRAAx] transform (qadd x y) (qadd c e) t ≐ qadd (transform x c t) (transform y e t) := by
  let f := reciprocal (qadd qone t)
  let v := reciprocal t
  have move : Γ ⊢[PRAAx] qsub (qmul (qadd x y) f) (qadd c e) ≐ qadd (qsub (qmul x f) c) (qsub (qmul y f) e) :=
    (qsub_congr (right_product_sum x y f) (.eqRefl _)).eqTrans
      (sum_difference (qmul x f) c (qmul y f) e)
  exact (qmul_congr move (.eqRefl v)).eqTrans (right_product_sum _ _ v)

theorem transform_subtract (x y c e t : PTm n) :
    Γ ⊢[PRAAx] transform (qsub x y) (qsub c e) t ≐ qsub (transform x c t) (transform y e t) := by
  let f := reciprocal (qadd qone t)
  let v := reciprocal t
  have move : Γ ⊢[PRAAx] qsub (qmul (qsub x y) f) (qsub c e) ≐ qsub (qsub (qmul x f) c) (qsub (qmul y f) e) :=
    (qsub_congr (right_product_difference x y f) (.eqRefl _)).eqTrans
      (difference_identity (qmul x f) (qmul y f) c e)
  exact (qmul_congr move (.eqRefl v)).eqTrans (right_product_difference _ _ v)

theorem transform_scale (x c t s : PTm n) :
    Γ ⊢[PRAAx] transform (qmul s x) (qmul s c) t ≐ qmul s (transform x c t) := by
  let f := reciprocal (qadd qone t)
  let v := reciprocal t
  have shifted : Γ ⊢[PRAAx] qsub (qmul (qmul s x) f) (qmul s c) ≐ qmul s (qsub (qmul x f) c) :=
    (qsub_congr (qmul_associative s x f) (.eqRefl _)).eqTrans
      (multiplication_difference s (qmul x f) c)
  exact (qmul_congr shifted (.eqRefl v)).eqTrans (qmul_associative s _ v)

private theorem transform_congr {x x' c c' t t' : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ x') (hc : Γ ⊢[PRAAx] c ≐ c') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] transform x c t ≐ transform x' c' t' := by
  ipra_congr (transform (var 0) (var 1) (var 2) : PTm 3) with [hx,hc,ht]

private theorem transform_zero (t : PTm n) : Γ ⊢[PRAAx] transform qzero qzero t ≐ qzero := by
  exact (qmul_congr ((qsub_congr (qmul_zero_left _) (.eqRefl _)).eqTrans
    (GaussianCoefficientNormOrder.qsub_self qzero)) (.eqRefl _)).eqTrans (qmul_zero_left _)

def transformData (x y t : PTm n) : PTm n := pairT x (pairT y t)

def rowBody (f g : PTm 2) : PTm 2 :=
  transform (inst2 f (var 0) (fstT (var 1)))
    (inst2 g (var 0) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))

def rowSum (f g : PTm 2) (N x y t : PTm n) : PTm n := sum (rowBody f g) N (transformData x y t)

ipra_subst transformData
ipra_subst rowSum

theorem row_at (f g : PTm 2) (i x y t : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody f g) i (transformData x y t) ≐
      transform (inst2 f i x) (inst2 g i y) t := by
  have tail := snd_pair (Γ := Γ) x (pairT y t)
  change Γ ⊢[PRAAx] Syn.subst ![i,transformData x y t] (rowBody f g) ≐ _
  simp only [rowBody,PrimeRemainderCenteredTransform.subst_transform,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact transform_congr
    (congrInst2 f (.eqRefl i) (fst_pair x (pairT y t)))
    (congrInst2 g (.eqRefl i) ((congrFst tail).eqTrans (fst_pair y t)))
    ((congrSnd tail).eqTrans (snd_pair y t))

/-- Taking the centered transform commutes with the exact finite
summation of separate shifted and pole-center rows. -/
theorem row_sum_transform (f g : PTm 2) (N x y t : PTm n) :
    Γ ⊢[PRAAx] rowSum f g N x y t ≐ transform (sum f N x) (sum g N y) t := by
  let P : Fm PTm (n+1) := rowSum f g (var 0) (Syn.shift x) (Syn.shift y) (Syn.shift t) ≐
    transform (sum f (var 0) (Syn.shift x)) (sum g (var 0) (Syn.shift y)) (Syn.shift t)
  ipra_qfind_at N with P [P]
  · exact (GaussianRationalFiniteSum.sum_zero (rowBody f g) (transformData x y t)).eqTrans
      ((transform_congr (GaussianRationalFiniteSum.sum_zero f x) (GaussianRationalFiniteSum.sum_zero g y) (.eqRefl t)).eqTrans
        (transform_zero t)).eqSymm
  · let i : PTm (n+1) := var 0
    let X := Syn.shift x
    let Y := Syn.shift y
    let T := Syn.shift t
    let Δ := P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] rowSum f g i X Y T ≐ transform (sum f i X) (sum g i Y) T := Prf.hyp0
    have read := GaussianRationalFiniteSum.sum_succ (Γ := Δ) (rowBody f g) i (transformData X Y T)
    have after := (transform_congr (Γ := Δ) (GaussianRationalFiniteSum.sum_succ f i X)
      (GaussianRationalFiniteSum.sum_succ g i Y) (.eqRefl T)).eqTrans
      (transform_add (sum f i X) (inst2 f i X) (sum g i Y) (inst2 g i Y) T)
    exact read.eqTrans ((qadd_congr ih (row_at f g i X Y T)).eqTrans after.eqSymm)

theorem fine_transform_constant (a g S j : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) :
    let t := physicalPoint a g S j
    Γ ⊢[PRAAx] transform qone qone t ≐ qsub qzero (reciprocal (qadd qone t)) := by
  intro t
  let b := meshBase a S
  let m := meshIncrement a g S j
  let k := cubicNumerator m b
  have hb := mesh_base_positive a S ha hS
  have hk := numerator_positive m b (mesh_increment_positive a g S j hg hS) hb
  have e : Γ ⊢[PRAAx] t ≐ PrimeRemainderCenteredTransform.rateAt b k :=
    (physical_point_at_ratio a g S j ha hS).eqTrans (physical_center m b hb).eqSymm
  have changeArg : Γ ⊢[PRAAx] reciprocal (qadd qone (PrimeRemainderCenteredTransform.rateAt b k)) ≐
      reciprocal (qadd qone t) := by
    ipra_congr (reciprocal (qadd (var 0) (var 1)) : PTm 2) with [.eqRefl qone,e.eqSymm]
  exact (transform_congr (.eqRefl qone) (.eqRefl qone) e).eqTrans
    ((constant_at_positive_node b k hb hk).eqTrans (qsub_congr (.eqRefl qzero) changeArg))

/-- Subtracting one in both original normalized means contributes
the exact positive mean correction at the fine physical node. -/
theorem normalized_mean_transform (q a g S j A C : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) :
    let t := physicalPoint a g S j
    let P := StandardGaussianFiniteFolds.naturalPoint (LeanProofs.IPRA.AnalyticNumberTheory.Totient.phi q)
    Γ ⊢[PRAAx] transform (quotient (qsub A qone) P) (quotient (qsub C qone) P) t ≐
      qadd (qmul (meanFactor q) (transform A C t)) (meanCorrection q a g S j) := by
  intro t P
  let s := meanFactor q
  let f := reciprocal (qadd qone t)
  let v := transform A C t
  have prelim := (transform_congr (Γ := Γ) (qmul_commutative (qsub A qone) s)
    (qmul_commutative (qsub C qone) s) (.eqRefl t)).eqTrans (transform_scale (qsub A qone) (qsub C qone) t s)
  have sign : Γ ⊢[PRAAx] qsub v (qsub qzero f) ≐ qadd v f :=
    (qsub_congr (.eqRefl v) (qzero_add (qnegative f) (qnegative_canonical f))).eqTrans
      (qadd_congr (.eqRefl v) (negative_involution f (reciprocal_canonical (qadd qone t))))
  have inner := (transform_subtract A qone C qone t).eqTrans
    ((qsub_congr (.eqRefl v) (fine_transform_constant a g S j ha hg hS)).eqTrans sign)
  exact prelim.eqTrans ((qmul_congr (.eqRefl s) inner).eqTrans (qmul_add s v f))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeanAlgebra
