import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvenRetraction
import IPRADerivations.Algebra.FiniteSeries.LinearImage

/-! # The projection annihilates γ times the image of the base

For normalized base vectors the embedding evaluates the vector at 1 + γ².
Each term of this evaluation has degree below D in 1 + γ², so multiplication
by γ produces only odd powers of degree below 2D. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem even_odd_eval (q D R S r s U V : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt r (pw q (two*D))) :
    let Y := MonicBasis.basis q (two*D) one
    Γ ⊢[PRAAx] inst2 evenRetraction
      (monicMul q (two*D) r s Y (monicEval q (two*D) r s (shiftedSquare q (two*D) r s Y) D V))
      (evenData q D R S U) ≐ digitRows q D zero := by
  have pos := le_trans Common.one_le_two hq
  have hJ := Common.one_le_two_mul D hD
  have add := even_additive q D R S U pos
  have scale := even_scale q D R S U pos
  refine map_action_zero evenRetraction monicEvalTerm _ _ _ _ _ _ _ _ _ pos add ?_
  ipra_enter [hi] with [hq,pos,hD,hJ,hr,add,scale] using [subst_crossData,subst_shiftedSquare,
    subst_evenData,MonicBasis.subst_basis,subst_coeffAdditive,subst_homNatScale,pw]
  refine (congrInst2 evenRetraction (mul_pair_congr _ _ _ _ (.eqRefl _)
    (monic_eval_term _ _ _ _ _ _ _)) (.eqRefl _)).eqTrans ?_
  refine map_action_scale_zero _ _ _ _ _ _ _ _ _ _ pos hJ scale ?_
  refine map_odd_shifted_power _ _ _ _ _ _ _ _ _ hq hJ hr add scale ?_
  ipra_enter [hj] with [hq,hD,hr,hi] using [subst_evenData,MonicBasis.subst_basis,pw]
  exact odd_power _ _ _ _ _ _ _ _ hq hD hr (lt_of_lt_of_le hj hi)

theorem even_kills_image (f : PTm 2) (q D R S r s U x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q (two*D) r s x)
    (hx : Γ ⊢[PRAAx] inst2 f (MonicBasis.basis q D one) x ≐
      shiftedSquare q (two*D) r s (MonicBasis.basis q (two*D) one)) :
    Γ ⊢[PRAAx] killsImage f evenRetraction q D (two*D) r s x (evenData q D R S U)
      (MonicBasis.basis q (two*D) one) := by
  unfold killsImage
  ipra_enter [fixed] with [hq,hD,hR,hr,hom,hx] using [subst_inst2,subst_coeffScale,
    subst_coeffMul,subst_coeffZero,subst_coeffHom,subst_evenData,MonicBasis.subst_basis,subst_shiftedSquare,pw]
  ipra_scope V sh Δ shifting [q,D,R,S]
  have d := le_trans Common.one_le_two hD
  have self := (monic_eval_self q' D' R' S' V hq hD hR).eqTrans fixed
  have eval := (congrInst2 f self.eqSymm (.eqRefl _)).eqTrans
    (map_monic_eval f _ _ _ _ _ _ _ _ _ _ _ hq d hR (Common.one_le_two_mul _ d) hr hom)
  refine (congrInst2 evenRetraction (mul_pair_congr _ _ _ _ (.eqRefl _) eval) (.eqRefl _)).eqTrans ?_
  ipra_rw [hx] using [subst_inst2,subst_coeffMul,subst_monicEval]
  exact even_odd_eval _ _ _ _ _ _ _ _ hq d hr

#print axioms even_odd_eval
#print axioms even_kills_image

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
