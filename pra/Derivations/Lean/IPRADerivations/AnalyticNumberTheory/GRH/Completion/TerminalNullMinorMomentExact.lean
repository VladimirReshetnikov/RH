import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentWord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentIntegral

/-! Bounded moments equal the unreduced natural projection on the
coordinate vectors. No modular reduction occurs in this equality. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)
open MinorLift (fixedData subst_fixedData)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFubini (rowSumBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_term (p F S H Q A l J c U b e w : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le F (succ U))
    (h : Γ ⊢[PRAAx] within b e Q U) :
    let d := fixedData p F S H Q A l J c U
    let T := vectors p F J c (degreeCounts b e Q) Q
    Γ ⊢[PRAAx] inst2 (rowSumBody square) w (pairT (pw (succ U) Q) (frame d (succ U) Q b e)) ≐
      inst2 (embedBody (natCode projectedTerm)) w (pairT (projectData p F S H Q A T) l) := by
  intro d T
  rw [visible_body_at]
  refine (row_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (qmul_congr (.eqRefl _) (recover_word _ _ _ _ _ _ _ _ _ hp hF hU h)).eqTrans ?_
  exact (qmul_commutative _ _).eqTrans ((visible_mul _ _).eqSymm.eqTrans
    (visible_congr (projected_term_at _ _ _ _ _ _ _ _ _).eqSymm))

theorem exact_projection (p F S H Q A l J c U b e : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le F (succ U))
    (h : Γ ⊢[PRAAx] within b e Q U) :
    Γ ⊢[PRAAx] moment (fixedData p F S H Q A l J c U) F Q (succ U) b e ≐
      visibleNat (projectedSum p F S H Q A (vectors p F J c (degreeCounts b e Q) Q) l) := by
  refine (transpose _ _ _ _ _ _).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (visible_sum projectedTerm _ _).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded (rowSumBody square) _ _ _ _ ?_
  ipra_enter [_hw] with [hp,hF,hU,h] using [subst_pairT,subst_within,subst_vectors,subst_degreeCounts,
    subst_projectData,subst_fixedData,subst_frame]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact project_term _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hU h

#print axioms project_term
#print axioms exact_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
