import IPRADerivations.Algebra.FiniteSeries.JetMap

/-! Transport a scalar action at a fixed scalar. The natural
representatives of the scalar may differ at the two moduli. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def homScale (f : PTm 2) (Q D p I x a b : PTm n) :=
  Fm.all (inst2 f (coeffScale (Syn.shift Q) (Syn.shift D) (Syn.shift a) (var 0)) (Syn.shift x) ≐
    coeffScale (Syn.shift p) (Syn.shift I) (Syn.shift b) (inst2 f (var 0) (Syn.shift x)))
omit [Coefficients] in
ipra_subst homScale [subst_inst2,subst_coeffScale,Syn.subst_shift,Syn.shift_subst]

theorem coeff_map_scale (f : PTm 2) (Q D p I x a b V : PTm n)
    (h : Γ ⊢[PRAAx] homScale f Q D p I x a b) :
    Γ ⊢[PRAAx] inst2 f (coeffScale Q D a V) x ≐ coeffScale p I b (inst2 f V x) := by
  ipra_elim h at V using [homScale,subst_inst2,subst_coeffScale]

theorem jet_map_scale_to (f : PTm 2) (Q D p I x N a b A : PTm n)
    (h : Γ ⊢[PRAAx] homScale f Q D p I x a b) :
    Γ ⊢[PRAAx] jetMap f N x (jetScale Q D N a A) ≐ jetScale p I N b (jetMap f N x A) := by
  refine sequence_congr_bounded (jetMapBody f) jetScaleBody _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_homScale,subst_jetScale,subst_jetScaleData,subst_jetMap]
  refine (jet_map_body f _ _ _).eqTrans (Prf.eqTrans ?_ (jet_scale_body _ _ _ _ _).eqSymm)
  refine (congrInst2 f (jet_scale_at _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact (coeff_map_scale f _ _ _ _ _ _ _ _ h).eqTrans
    (scalar_right_congr _ _ _ (jet_map_at f _ _ _ _ hi).eqSymm)

theorem jet_map_scale (f : PTm 2) (Q D p I x N a A : PTm n)
    (h : Γ ⊢[PRAAx] homScale f Q D p I x a a) :
    Γ ⊢[PRAAx] jetMap f N x (jetScale Q D N a A) ≐ jetScale p I N a (jetMap f N x A) :=
  jet_map_scale_to _ _ _ _ _ _ _ _ _ _ h

#print axioms subst_homScale
#print axioms coeff_map_scale
#print axioms jet_map_scale_to
#print axioms jet_map_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
