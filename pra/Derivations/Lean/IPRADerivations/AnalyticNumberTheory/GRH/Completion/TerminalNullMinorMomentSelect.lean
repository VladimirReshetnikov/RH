import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentBounded
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.GroupAlgebra

/-! Collapse the entire projection over coordinate words to its sole
selected term before taking a residue. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorLift (fixedData subst_fixedData)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_unique (p F S H Q A l J c P : PTm n)
    (h : Γ ⊢[PRAAx] fits p F J c P Q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] projectedSum p F S H Q A (vectors p F J c P Q) l ≐
      entry (liftMul p F S H A (wordBasis p F S H Q (position p F J c P Q))) l := by
  refine (ga_sum_single projectedTerm (position_lt _ _ _ _ _ _ h) ?_).eqTrans ?_
  · ipra_enter [hw,ne] with [h,hF] using [subst_position,subst_pairT,subst_projectData,
      subst_fits,subst_vectors]
    refine (projected_term_at _ _ _ _ _ _ _ _ _).eqTrans ?_
    exact (congrMul (weight_miss _ _ _ _ _ _ _ h hF hw ne) (.eqRefl _)).eqTrans (zero_mul _)
  · refine (projected_term_at _ _ _ _ _ _ _ _ _).eqTrans ?_
    exact (congrMul (weight_hit _ _ _ _ _ _ h hF) (.eqRefl _)).eqTrans (one_mul _)

theorem basis_value (p F S H Q A l J c U b e : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le F (succ U))
    (h : Γ ⊢[PRAAx] within b e Q U) (fit : Γ ⊢[PRAAx] fits p F J c (degreeCounts b e Q) Q) :
    Γ ⊢[PRAAx] moment (fixedData p F S H Q A l J c U) F Q (succ U) b e ≐
      MinorLift.basis p F S H Q A l (position p F J c (degreeCounts b e Q) Q) :=
  (exact_projection _ _ _ _ _ _ _ _ _ _ _ _ hp hF hU h).eqTrans
    (visible_congr (project_unique _ _ _ _ _ _ _ _ _ _ fit hF))

#print axioms project_unique
#print axioms basis_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
