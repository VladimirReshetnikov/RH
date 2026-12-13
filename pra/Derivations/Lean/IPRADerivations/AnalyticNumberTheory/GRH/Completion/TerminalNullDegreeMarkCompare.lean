import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkSpecialization

/-! Equality on the target power vectors identifies the homogeneous
coefficients of a linear substitution, even for mixed-degree inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalMonicReconstruction (spike_hit)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open RationalGaussianEmbedding (embed embed_canonical)
open MinorSubst (digitTotal powerVector subst_powerVector linearApply subst_linearApply
  linearInRange subst_linearInRange seriesAgree series_unique bufferBody buffer_body_at
  linear_image_prefix_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def samePart (F V : PTm 2) (x M m N U d J : PTm n) :=
  let w := powerVector (succ (Syn.shift d)) (var 0) (Syn.shift U)
  Fm.all (part F (Syn.shift x) (Syn.shift d) (Syn.shift N) (Syn.shift J)
    (linearApply (Syn.shift M) w (Syn.shift m) (Syn.shift N)) ≐
    part V (Syn.shift x) (Syn.shift d) (Syn.shift U) (pw (succ (Syn.shift d)) (Syn.shift U)) w)
ipra_subst samePart [subst_part,subst_linearApply,subst_powerVector,pw,subst_ap2,
  Syn.subst_shift,Syn.shift_subst]

theorem series_agree (F V : PTm 2) (x M m N U d J : PTm n)
    (range : Γ ⊢[PRAAx] linearInRange M m N U)
    (agree : Γ ⊢[PRAAx] samePart F V x M m N U d J) :
    let T := pw (succ d) U
    let P := image F x M m N d T J
    Γ ⊢[PRAAx] seriesAgree bufferBody (homogeneousBody V) T (pairT P (d*T)) (partData x d U) := by
  unfold seriesAgree
  ipra_enter [] with [range] using [subst_pairT,subst_partData,subst_image,subst_linearInRange,
    pw,subst_ap2]
  exact (substituted_series F _ _ _ _ _ _ _ _ range).eqTrans
    (agree.allOpen.eqTrans (part_series V _ _ _ _))

theorem image_entry (F V : PTm 2) (x M m N U d J i : PTm n)
    (range : Γ ⊢[PRAAx] linearInRange M m N U)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) (di : Γ ⊢[PRAAx] digitTotal (succ d) U i ≐ d)
    (agree : Γ ⊢[PRAAx] samePart F V x M m N U d J) :
    let T := pw (succ d) U
    let P := image F x M m N d T J
    Γ ⊢[PRAAx] exponentCoefficient P (d*T) i ≐ embed (inst2 V i x) := by
  intro T P
  have e := series_unique _ _ _ _ _ _ hi (series_agree F V _ _ _ _ _ _ _ range agree)
  have can : Γ ⊢[PRAAx] canonical (exponentCoefficient P (d*T) i) :=
    canonical_congr (linear_image_prefix_coefficient _ _ _ _ _ _ _ _ _ _)
      (GaussianRationalFiniteSum.sum_canonical _ _ _)
  refine (recode_eq _ can).eqSymm.eqTrans ?_
  refine (recode_congr (buffer_body_at _ _ _).eqSymm).eqTrans (e.eqTrans ?_)
  exact (recode_congr ((homogeneous_at V _ _ _ _).eqTrans
    (spike_hit _ _ _ di))).eqTrans (recode_eq _ (embed_canonical _))

#print axioms series_agree
#print axioms image_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
