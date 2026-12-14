import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaAdd

/-! Addition on coefficient tables is commutative and associative.
Scaling by a sum of scalars gives the sum of the scaled tables. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open HeckeColengthResidueAdd (sum_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_add_congr (q F N : PTm n) {A B A' B' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] jetAdd q F N A B ≐ jetAdd q F N A' B' := by
  ipra_congr (jetAdd (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q,.eqRefl F,.eqRefl N,hA,hB]

theorem jet_scale_congr (q F N : PTm n) {a a' A A' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hA : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] jetScale q F N a A ≐ jetScale q F N a' A' := by
  ipra_congr (jetScale (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q,.eqRefl F,.eqRefl N,ha,hA]

theorem jet_add_comm (q F N A B : PTm n) :
    Γ ⊢[PRAAx] jetAdd q F N A B ≐ jetAdd q F N B A := by
  apply sequence_congr_bounded jetAddBody jetAddBody
  ipra_enter [_hi] using [subst_jetAddData]
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact add_comm_vec _ _ _ _

theorem jet_add_assoc (q F N A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (jetAdd q F N A B) C ≐ jetAdd q F N A (jetAdd q F N B C) := by
  apply sequence_congr_bounded jetAddBody jetAddBody
  ipra_enter [hi] with [hq] using [subst_jetAddData,subst_jetAdd]
  ipra_scope i sh Δ shifting [q,F,N,A,B,C]
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact (sum_congr _ _ (jet_add_at q' F' N' A' B' i hi) (.eqRefl _)).eqTrans
    ((add_assoc_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _ (.eqRefl _) (jet_add_at q' F' N' B' C' i hi).eqSymm))

theorem jet_scale_add (q F N a b A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N (a+b) A ≐ jetAdd q F N (jetScale q F N a A) (jetScale q F N b A) := by
  apply sequence_congr_bounded jetScaleBody jetAddBody
  ipra_enter [hi] with [hq] using [subst_jetScaleData,subst_jetAddData,subst_jetScale]
  ipra_scope i sh Δ shifting [q,F,N,a,b,A]
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact (scalar_add_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _
    (jet_scale_at q' F' N' a' A' i hi).eqSymm (jet_scale_at q' F' N' b' A' i hi).eqSymm)

#print axioms jet_add_congr
#print axioms jet_scale_congr
#print axioms jet_add_comm
#print axioms jet_add_assoc
#print axioms jet_scale_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
