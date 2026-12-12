import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinExplicit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinLogCell
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinDirichletPrefix
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianPointwiseDistanceSearch

/-! Fold the original power-times-logarithm primitive on the same
finite grid as the two explicit Mellin summands. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLogFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerExponentCompactBounds (source)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum sum_multiply multiplyBody multiply_body_at)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalParameterTelescope (forward forward_at forward_sum)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open PrimeRemainderDyadicLaplaceLogNode (log_against_name)
open PrimeRemainderDyadicLaplaceQuadrature (Grid meshScale nodeDen nodeNum)
open PrimeRemainderMellinDirichletPrefix (mesh_ends_at_cutoff panels)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open RHContourMellinExplicit (log log_at plain plain_at)
open RHContourMellinGrid (log_bound)
open RHContourMellinLogCell (cellCost log_product_cell)
open RHContourMellinWindow (logNode)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid) (p z B : PTm 1)

def power (i x : PTm n) :=
  let E := scalarAt B x
  point (scalarAt p x) (shifted (shifted (scalarAt z x) E) E) E (nodeNum g i x) (nodeDen g x)

def productRow (i x : PTm n) := qmul (power g p z B i x) (logNode g i x)
def productBody : PTm 2 := productRow g p z B (var 0) (var 1)
def plainBody : PTm 2 := inst2 (plain g p z B) (var 0) (sndT (var 1))
def targetBody : PTm 2 := qadd (multiplyBody (log g p z B)) (plainBody g p z B)

ipra_subst power [point,subst_scalarAt,RHContourMellinWindow.subst_nodeNum,RHContourMellinWindow.subst_nodeDen]
ipra_subst productRow [RHContourMellinWindow.subst_logNode]

theorem product_at (i x : PTm n) : inst2 (productBody g p z B) i x = productRow g p z B i x := by
  simp only [productBody,inst2,subst_productRow,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem plain_at_data (c i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (plainBody g p z B) i (pairT c x) ≐ inst2 (plain g p z B) i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT c x] (plainBody g p z B) ≐ _
  simp only [plainBody,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (inst2 (plain g p z B) (var 0) (var 1) : PTm 2) with [.eqRefl i,snd_pair c x]

private theorem plain_sum (c N x : PTm n) :
    Γ ⊢[PRAAx] sum (plainBody g p z B) N (pairT c x) ≐ sum (plain g p z B) N x := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_live]
  simpa only [Syn.shift,subst_pairT] using plain_at_data g p z B (Syn.shift c) (var 0) (Syn.shift x)

theorem target_at (c i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (targetBody g p z B) i (pairT c x) ≐
      qadd (qmul c (inst2 (log g p z B) i x)) (inst2 (plain g p z B) i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT c x] (targetBody g p z B) ≐ _
  simp only [targetBody,GaussianRationalHorner.subst_qadd]
  exact qadd_congr (multiply_body_at _ _ _ _) (plain_at_data g p z B c i x)

theorem telescope (T R A x : PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) :
    let N := panels g T x
    let D := nodeDen g x
    let v := scalarAt g.gridClock x
    let P := scalarAt p x
    let t := monus (scalarAt g.logClock x) v
    let E := scalarAt B x
    let Z := shifted (scalarAt z x) E
    (Γ ⊢[PRAAx] source (shifted Z E) R E one) → (Γ ⊢[PRAAx] source Z R E one) →
    (Γ ⊢[PRAAx] le (R+one) D) → (Γ ⊢[PRAAx] le (v+v) P) → (Γ ⊢[PRAAx] le (v+v) t) →
    (Γ ⊢[PRAAx] le T (unit A)) →
    (Γ ⊢[PRAAx] le (meshScale g x*(nodeNum g N x+D)) (scalarAt g.source.horizon x)) →
    (Γ ⊢[PRAAx] distanceBounded (qsub (productRow g p z B N x) (productRow g p z B zero x))
      (qadd (qmul (coefficient (shifted Z E) E) (sum (log g p z B) N x)) (sum (plain g p z B) N x))
      (T*cellCost R T A) D) := by
  intro N D v P t E Z upper lower room pClock tClock cap horizon
  let c := coefficient (shifted Z E) E
  let F := productBody g p z B
  let G := targetBody g p z B
  let W := cellCost R T A
  let i := counterexample (forward F) G N x (pairT c x) W (D*D)
  let Δ := lt i N :: Γ
  have live : Δ ⊢[PRAAx] lt i N := Prf.hyp0
  have hD := unit_positive (Γ := Γ) v
  have extent := mesh_ends_at_cutoff g T x hT
  have nodeRead (j : PTm n) : Δ ⊢[PRAAx] nodeNum g j x ≐ D+j :=
    congrAdd (.eqRefl _) ((congrAdd off.wk (.eqRefl _)).eqTrans (zero_add _))
  let a := nodeNum g i x
  have step : Δ ⊢[PRAAx] nodeNum g (succ i) x ≐ a+one :=
    (nodeRead (succ i)).eqTrans ((by ipra_ring : Δ ⊢[PRAAx] D+succ i ≐ D+i+one).eqTrans
      (congrAdd (nodeRead i).eqSymm (.eqRefl _)))
  have ha : Δ ⊢[PRAAx] le D a := le_add_right _ _
  have hNext : Δ ⊢[PRAAx] le (nodeNum g (succ i) x) (nodeNum g N x) :=
    add_le_add_left _ (add_le_add_left _ live)
  have hLast : Δ ⊢[PRAAx] le (a+one) (T*D) :=
    le_congr step (.eqTrans (nodeRead N) extent.wk) hNext
  have logAt (j : PTm n) (hj : Δ ⊢[PRAAx] le (nodeNum g j x) (nodeNum g N x)) :=
    log_against_name (Γ := Δ) (nodeNum g j x) v (scalarAt g.logClock x) (scalarAt g.source.horizon x)
      (le_add_right _ _) (le_trans (mul_le_mul_left _ (add_le_add_right D hj)) horizon.wk)
  have hLog := logAt i (le_congr (.eqRefl _) (.eqRefl _) (add_le_add_left _ (add_le_add_left _ (le_of_lt live))))
  have hLog' : Δ ⊢[PRAAx] distanceBounded (logNode g (succ i) x)
      (GaussianPositiveRationalLogarithm.sample t (a+one) D) (num 8) (unit t) := by
    have same : Δ ⊢[PRAAx]
        GaussianPositiveRationalLogarithm.sample t (nodeNum g (succ i) x) D ≐
          GaussianPositiveRationalLogarithm.sample t (a+one) D := by
      ipra_congr (GaussianPositiveRationalLogarithm.sample (var 0) (var 1) (var 2) : PTm 3) with
        [.eqRefl t,step,.eqRefl D] using [GaussianPositiveRationalLogarithm.subst_sample]
    exact distance_congr (.eqRefl _) same (.eqRefl _) (.eqRefl _) (logAt (succ i) hNext)
  have hL : Δ ⊢[PRAAx] GaussianRationalMetric.bounded (logNode g i x) A one :=
    log_bound g i x A (le_trans (le_trans (le_add_right a one) hLast) (mul_le_mul_right D cap.wk))
  have raw := log_product_cell P t Z R E T a D (logNode g i x) (logNode g (succ i) x) A
    upper.wk lower.wk hD.wk ha hLast (le_trans room.wk ha)
    (le_congr (pw_add two v v) (.eqRefl _) (pw_le_pw_exp Common.one_le_two pClock.wk))
    (le_congr (pw_add two v v) (.eqRefl _) (pw_le_pw_exp Common.one_le_two tClock.wk)) hL hLog hLog'
  have left : Δ ⊢[PRAAx] inst2 (forward F) i x ≐
      qsub (qmul (point P (shifted Z E) E (a+one) D) (logNode g (succ i) x)) (productRow g p z B i x) := by
    rw [forward_at,product_at,product_at]
    have here : Δ ⊢[PRAAx] power g p z B (succ i) x ≐ point P (shifted Z E) E (a+one) D := by
      change Δ ⊢[PRAAx] point P (shifted Z E) E (nodeNum g (succ i) x) D ≐ _
      ipra_congr (point (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
        [.eqRefl P,.eqRefl (shifted Z E),.eqRefl E,step,.eqRefl D] using [point]
    exact qsub_congr (qmul_congr here (.eqRefl _)) (.eqRefl _)
  have right := target_at (Γ := Δ) g p z B c i x
  rw [log_at,plain_at] at right
  have rows := distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) raw
  have total := sum_distance_of_counterexample (forward F) G N x (pairT c x) W (D*D) (positive_product _ _ hD hD) rows
  have read := (GaussianRationalFiniteSum.sum_add (Γ := Γ)
    (multiplyBody (log g p z B)) (plainBody g p z B) N (pairT c x)).eqTrans
    (qadd_congr (sum_multiply (log g p z B) c N x) (plain_sum g p z B c N x))
  have boundary := forward_sum (Γ := Γ) F N x
  rw [product_at,product_at] at boundary
  have count : Γ ⊢[PRAAx] le N (T*D) := le_trans (le_add_left _ _) (le_congr extent.eqSymm (.eqRefl _) (le_refl _))
  have normalize : Γ ⊢[PRAAx] le ((N*W)*D) ((T*W)*(D*D)) := by ipra_le (𝔞 W*𝔞 D)*sl count
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hD hD) hD normalize
    (distance_congr boundary read (.eqRefl _) (.eqRefl _) total)

#print axioms telescope

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLogFold
