import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousSpecialize

/-! The equality of the two degree-d parts at every evaluation point
identifies the original Gaussian coefficient of the substituted order. -/

set_option autoImplicit false
set_option maxHeartbeats 1470000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalMonicReconstruction (spike_hit)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open RationalGaussianEmbedding (embed embed_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderPartAt (M m N U W A B h d J z : PTm n) :=
  orderPart W A B h d N J (linearApply M (powerVector (succ d) z U) m N)
ipra_subst orderPartAt [subst_orderPart,subst_linearApply,subst_powerVector]

def orderTargetAt (V Y E h d U z : PTm n) :=
  orderPart V Y E h d U (pw (succ d) U) (powerVector (succ d) z U)
ipra_subst orderTargetAt [subst_orderPart,subst_powerVector]

def sameOrderPart (M m N U W A B h d J V Y E : PTm n) := Fm.all
  (orderPartAt (Syn.shift M) (Syn.shift m) (Syn.shift N) (Syn.shift U)
    (Syn.shift W) (Syn.shift A) (Syn.shift B) (Syn.shift h) (Syn.shift d) (Syn.shift J) (var 0) ≐
   orderTargetAt (Syn.shift V) (Syn.shift Y) (Syn.shift E) (Syn.shift h) (Syn.shift d) (Syn.shift U) (var 0))
ipra_subst sameOrderPart [subst_orderPartAt,subst_orderTargetAt,Syn.subst_shift,Syn.shift_subst]

theorem order_series_agree (M m N U W A B h d J V Y E : PTm n)
    (range : Γ ⊢[PRAAx] linearInRange M m N U)
    (agree : Γ ⊢[PRAAx] sameOrderPart M m N U W A B h d J V Y E) :
    let T := pw (succ d) U
    let P := orderImage M m N d T W A B h J
    Γ ⊢[PRAAx] seriesAgree bufferBody selectedBody T (pairT P (d*T)) (selectedData V Y E h d U) := by
  unfold seriesAgree
  ipra_enter [] with [range] using [subst_pairT,subst_selectedData,subst_orderImage,subst_linearInRange,
    pw,subst_ap2]
  exact (order_image_series _ _ _ _ _ _ _ _ _ _ _ range).eqTrans
    (agree.allOpen.eqTrans (order_part_series _ _ _ _ _ _ _))

theorem order_image_entry (M m N U W A B h d J V Y E i : PTm n)
    (range : Γ ⊢[PRAAx] linearInRange M m N U)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) (di : Γ ⊢[PRAAx] digitTotal (succ d) U i ≐ d)
    (agree : Γ ⊢[PRAAx] sameOrderPart M m N U W A B h d J V Y E) :
    let T := pw (succ d) U
    let P := orderImage M m N d T W A B h J
    Γ ⊢[PRAAx] exponentCoefficient P (d*T) i ≐ embed (orderCoefficient V Y E i h) := by
  intro T P
  have e := series_unique _ _ _ _ _ _ hi
    (order_series_agree _ _ _ _ _ _ _ _ _ _ _ _ _ range agree)
  have can : Γ ⊢[PRAAx] canonical (exponentCoefficient P (d*T) i) :=
    canonical_congr (linear_image_prefix_coefficient _ _ _ _ _ _ _ _ _ _)
      (GaussianRationalFiniteSum.sum_canonical _ _ _)
  refine (recode_eq _ can).eqSymm.eqTrans ?_
  refine (recode_congr (buffer_body_at _ _ _).eqSymm).eqTrans (e.eqTrans ?_)
  exact (recode_congr ((selected_body_at _ _ _ _ _ _ _).eqTrans
    (spike_hit _ _ _ di))).eqTrans (recode_eq _ (embed_canonical _))

#print axioms order_series_agree
#print axioms order_image_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
