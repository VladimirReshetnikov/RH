import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinGrid

/-! The named exponential sum decomposes exactly into three simple
quadratures and the original prime Mellin quadrature. Only replacing
the Taylor polynomial by the corresponding named power costs error. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinExplicit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_succ sum_zero)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRoundedPower (distance_mul_left)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample)
open RHContourMellinGrid (ready point_distance)
open RHContourMellinWindow (weight logNode value weightBody weight_at data)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WindowBridgeSum (mellinBody mellinPower times times_at prefixBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid) (t u B : PTm 1)

def barData (x p C E : PTm n) := pairT x (pairT p (pairT C E))

def barValue (i x p C E : PTm n) :=
  let a := nodeNum g i x
  let b := nodeDen g x
  qmul (radiusPoint one b) (qmul (inst2 (mellinBody g t u B) i x)
    (sample p a b (monus E C) E))

ipra_subst barValue

def bar : PTm 2 :=
  let r := sndT (var 1)
  barValue g t u B (var 0) (fstT (var 1)) (fstT r) (fstT (sndT r)) (sndT (sndT r))

def log : PTm 2 :=
  qmul (radiusPoint one (nodeDen g (var 1)))
    (qmul (mellinBody g t u B) (logNode g (var 0) (var 1)))

def plain : PTm 2 :=
  qmul (radiusPoint one (nodeDen g (var 1))) (mellinBody g t u B)

def explicit (N x p C E K κ f : PTm n) :=
  qadd (qadd (qmul K (sum (bar g t u B) N (barData x p C E)))
    (qmul (reciprocal f) (sum (log g t u B) N x))) (qmul κ (sum (plain g t u B) N x))

def report (N x p C E K κ f : PTm n) :=
  qsub (explicit g t u B N x p C E K κ f) (sum (nodeBody g t u B) N x)

def named : PTm 2 :=
  qmul (weightBody g) (inst2 (mellinBody g t u B) (var 0) (fstT (fstT (var 1))))

ipra_subst barData
ipra_subst explicit
ipra_subst report

theorem power_at (i x : PTm n) :
    inst2 (mellinBody g t u B) i x = mellinPower g t u B i x := by
  simp [inst2,mellinBody,mellinPower,point,nodeNum,nodeDen,subst_scalarAt]

theorem bar_at (i x p C E : PTm n) :
    Γ ⊢[PRAAx] inst2 (bar g t u B) i (barData x p C E) ≐
      qmul (radiusPoint one (nodeDen g x)) (qmul (mellinPower g t u B i x)
        (sample p (nodeNum g i x) (nodeDen g x) (monus E C) E)) := by
  rw [← power_at]
  change Γ ⊢[PRAAx] Syn.subst ![i,barData x p C E] (bar g t u B) ≐ barValue g t u B i x p C E
  simp only [bar,barData,subst_barValue,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair]

theorem log_at (i x : PTm n) :
    inst2 (log g t u B) i x =
      qmul (radiusPoint one (nodeDen g x)) (qmul (mellinPower g t u B i x) (logNode g i x)) := by
  rw [← power_at]
  simp [inst2,log,nodeDen,subst_scalarAt]

theorem plain_at (i x : PTm n) :
    inst2 (plain g t u B) i x =
      qmul (radiusPoint one (nodeDen g x)) (mellinPower g t u B i x) := by
  rw [← power_at]
  simp [inst2,plain,nodeDen,subst_scalarAt]

theorem named_at (i x p C E K κ f : PTm n) :
    Γ ⊢[PRAAx] inst2 (named g t u B) i (data x p C E K κ f) ≐
      qmul (weight g i x p C E K κ f) (mellinPower g t u B i x) := by
  rw [← power_at]
  change Γ ⊢[PRAAx] Syn.subst ![i,data x p C E K κ f] (named g t u B) ≐ _
  simp only [named,GaussianRationalHorner.subst_qmul,subst_inst2,subst_fstT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  refine GaussianRationalSyntheticDivision.qmul_congr (weight_at g i x p C E K κ f) ?_
  unfold data RHContourMellinWindow.scaleData
  ipra_rw [fst_pair,fst_pair]

private theorem combine (K A R H κ V Q δ r h w t β : PTm n)
    (hb : Γ ⊢[PRAAx] β ≐ qmul δ (qmul t r)) :
    Γ ⊢[PRAAx] qadd (qsub (qadd (qadd (qmul K A) (qmul R H)) (qmul κ V)) Q)
      (qmul (qsub (qmul δ (qadd (qadd (qmul K r) (qmul R h)) κ)) w) t) ≐
      qsub (qadd (qadd (qmul K (qadd A β)) (qmul R (qadd H (qmul δ (qmul t h)))))
        (qmul κ (qadd V (qmul δ t)))) (qadd Q (qmul t w)) := by
  ipra_gauss_eq with [hb]

theorem exact_report (N x p C E K κ f : PTm n) :
    Γ ⊢[PRAAx] sum (named g t u B) N (data x p C E K κ f) ≐
      report g t u B N x p C E K κ f := by
  ipra_induct N
  · unfold report explicit
    ipra_qsum_unfold
    ipra_gauss_eq
  · ipra_step [ih]
    unfold report explicit at ih ⊢
    ipra_qsum_unfold
    ipra_scope i sh Δ shifting [x,p,C,E,K,κ,f]
    refine (GaussianRationalSyntheticDivision.qadd_congr ih (named_at g t u B i x' p' C' E' K' κ' f')).eqTrans ?_
    rw [log_at,plain_at,← WindowBridgeSum.prefix_is_node_body,times_at,power_at]
    unfold weight
    exact combine _ _ _ _ _ _ _ _ _ _ _ _ _ (bar_at g t u B i x' p' C' E')

#print axioms exact_report

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinExplicit
