import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetMul

/-! Reassociate table multiplication without extending either intermediate table. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_mul_congr (q F R S N : PTm n) {A B A' B' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] jetMul q F R S N A B ≐ jetMul q F R S N A' B' := by
  ipra_congr (jetMul (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl q,.eqRefl F,.eqRefl R,.eqRefl S,.eqRefl N,hA,hB]

theorem jet_mul_assoc (q F R S N A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] mul (mul A B) C ≐ mul A (mul B C) := by
  dsimp only
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq,hF,hR] using [subst_productData,subst_jetMul,pw]
  ipra_scope m sh Δ shifting [q,F,R,S,N,A,B,C]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (product_at _ _ _ _ _ _ _ _ _).eqSymm)
  have refl (X : PTm (n+1)) : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 jetEntry (var 0) (Syn.shift X) ≐ inst2 jetEntry (var 0) (Syn.shift X)) := by
    ipra_enter [_hi]
    exact .eqRefl _
  refine .eqTrans (cauchy_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (jet_read _ _ _ _ hm) (refl C')) ?_
  exact (cauchy_assoc jetEntry jetEntry jetEntry q' F' R' S' A' B' C' m hq hF hR).eqTrans
    (cauchy_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (refl A') (jet_read _ _ _ _ hm)).eqSymm

#print axioms jet_mul_congr
#print axioms jet_mul_assoc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
