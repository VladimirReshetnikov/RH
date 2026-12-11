import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryPhases
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinSlacks

/-! A computable absolute value for real Mellin coefficients. On a
nonnegative tail it is the original code, so all corrections are
confined to the initial segment. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealMagnitude

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg sg_zero)
open ChartDictionaryPhases (select select_zero select_one subst_select)
open GaussianPositiveRealArithmetic (positive sign sign_congr positive_congr positive_zero positive_add)
open GaussianRationalHorner (canonical qadd qzero)
open GaussianRationalMetric (qnegative qnegative_canonical subst_qnegative qsub bounded)
open GaussianRationalReciprocal (bounded_negative)
open KernelNodesWeighted (sign_negative)
open RationalGaussianEmbedding (axis axis_negative)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def magnitude (w : PTm n) : PTm n :=
  let a := numeratorOf (fstT w)
  select (sg (monus a.neg a.pos)) (qnegative w) w

ipra_subst magnitude [subst_select,sg,numeratorOf,ZT.subst,subst_qnegative]

theorem unchanged (w : PTm n) (h : Γ ⊢[PRAAx] positive w) :
    Γ ⊢[PRAAx] magnitude w ≐ w :=
  select_zero _ _ ((Common.congrSg h.andE₂).eqTrans sg_zero)

theorem cases (w : PTm n) (h : Γ ⊢[PRAAx] axis w) :
    Γ ⊢[PRAAx] ((magnitude w ≐ w) ⋏ positive w) ⋎ ((magnitude w ≐ qnegative w) ⋏ positive (qnegative w)) := by
  let a := numeratorOf (fstT w)
  ipra_cases (lt_or_le a.pos a.neg) as [neg,nonneg] with [h]
  · have bit := Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ neg)
    exact .orI₂ (.andI (select_one _ _ bit) (.andI (axis_negative w h)
      (sign_congr (fst_pair _ _).eqSymm (sign_negative _ (le_of_lt neg)))))
  · have hw := Prf.andI h nonneg
    exact .orI₁ (.andI (unchanged w hw) hw)

theorem nonnegative (w : PTm n) (h : Γ ⊢[PRAAx] axis w) :
    Γ ⊢[PRAAx] positive (magnitude w) := by
  ipra_rcases cases w h as ⟨e,p⟩ | ⟨e,p⟩
  all_goals exact positive_congr e.eqSymm p

theorem slacks (w W b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hw : Γ ⊢[PRAAx] axis w)
    (cw : Γ ⊢[PRAAx] canonical w) (bound : Γ ⊢[PRAAx] bounded w W b) :
    let r := magnitude w
    Γ ⊢[PRAAx] positive r ⋏ canonical r ⋏ bounded r W b ⋏ positive (qsub r w) ⋏ positive (qadd r w) := by
  dsimp only
  ipra_rcases cases w hw as ⟨e,p⟩ | ⟨e,p⟩ with [hb,cw,bound]
  · ipra_rw [e]
    exact .andI p (.andI cw (.andI bound (.andI
      (positive_congr (by ipra_gauss_eq) positive_zero) (positive_add _ _ p p))))
  · ipra_rw [e]
    exact .andI p (.andI (qnegative_canonical w) (.andI (bounded_negative _ _ _ hb bound)
      (.andI (positive_congr (by ipra_gauss_eq) (positive_add _ _ p p))
        (positive_congr (by ipra_gauss_eq) positive_zero))))

#print axioms unchanged
#print axioms nonnegative
#print axioms slacks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealMagnitude
