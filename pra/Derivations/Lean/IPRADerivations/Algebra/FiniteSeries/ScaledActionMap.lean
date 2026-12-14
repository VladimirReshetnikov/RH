import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.BinomialMap

/-! # Map a naturally scaled action on a truncated series

Every entry scaled here is a product. The homomorphism need only
preserve addition and multiplication on the coefficient codes. The
two moduli may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem jet_map_scaled_act (f : PTm 2) (Q D R S q J r s x N a C A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x) :
    Γ ⊢[PRAAx] jetMap f N x (jetScale Q D N a (jetAct Q D R S N C A)) ≐
      jetScale q J N a (jetAct q J r s N (inst2 f C x) (jetMap f N x A)) := by
  refine sequence_congr_bounded (jetMapBody f) jetScaleBody _ _ _ ?_
  ipra_enter [hi] with [hQ,hq,hom] using [subst_coeffHom,subst_jetScale,subst_jetScaleData,
    subst_jetAct,subst_jetMap,subst_inst2]
  refine (jet_map_body f _ _ _).eqTrans (Prf.eqTrans ?_ (jet_scale_body _ _ _ _ _).eqSymm)
  refine (congrInst2 f ((jet_scale_at _ _ _ _ _ _ hi).eqTrans
    (scalar_right_congr _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hi))) (.eqRefl _)).eqTrans ?_
  refine (coeff_map_scaled_product f _ _ _ _ _ _ _ _ _ _ _ _ hQ hq hom).eqTrans ?_
  exact scalar_right_congr _ _ _ ((mul_pair_congr _ _ _ _ (.eqRefl _)
    (jet_map_at f _ _ _ _ hi).eqSymm).eqTrans (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)

theorem jet_map_scaled_act_power (f : PTm 2) (Q D R S q J r s x N a X k A i : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x) :
    Γ ⊢[PRAAx] jetMap f N x (jetScale Q D N a
      (jetAct Q D R S N (coeffPower Q D R S X k) (jetPower Q D R S N A i))) ≐
      jetScale q J N a (jetAct q J r s N (coeffPower q J r s (inst2 f X x) k)
        (jetPower q J r s N (jetMap f N x A) i)) := by
  refine (jet_map_scaled_act f _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hq hom).eqTrans ?_
  ipra_rw [coeff_map_power f _ _ _ _ _ _ _ _ _ X k hom,
    jet_map_power f _ _ _ _ _ _ _ _ _ N A i hom] using [subst_jetScale,subst_jetAct]

#print axioms jet_map_scaled_act
#print axioms jet_map_scaled_act_power

end LeanProofs.IPRA.Algebra.FiniteSeries
