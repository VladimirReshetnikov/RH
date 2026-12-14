import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetMul
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFoldAction

/-! Lift a weighted product identity for pairs of coefficients to the
whole truncated Cauchy product. Both weights and the algebra element
are fixed throughout the summation. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetActionRow (q F R S N a X b A B C D i : PTm n) :=
  let mul := monicMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
  let scale := scalarVector (Syn.shift q) (Syn.shift F)
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    scale (Syn.shift a) (mul (Syn.shift X) (scale (Syn.shift b)
      (mul (entry (Syn.shift A) (Syn.shift i)) (entry (Syn.shift B) (var 0))))) ≐
    mul (entry (Syn.shift C) (Syn.shift i)) (entry (Syn.shift D) (var 0)))
ipra_subst jetActionRow [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_scalarVector,subst_monicMul]

def jetActionPairs (q F R S N a X b A B C D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    jetActionRow (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
      (Syn.shift a) (Syn.shift X) (Syn.shift b) (Syn.shift A) (Syn.shift B) (Syn.shift C)
      (Syn.shift D) (var 0))
ipra_subst jetActionPairs [Syn.subst_shift,Syn.shift_subst,subst_jetActionRow]

private theorem pair_at (q F R S N a X b A B C D i j : PTm n)
    (h : Γ ⊢[PRAAx] jetActionPairs q F R S N a X b A B C D)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] scalarVector q F a (monicMul q F R S X (scalarVector q F b
      (monicMul q F R S (entry A i) (entry B j)))) ≐ monicMul q F R S (entry C i) (entry D j) := by
  have row : Γ ⊢[PRAAx] jetActionRow q F R S N a X b A B C D i := by
    ipra_elim h at i with [hi] using [jetActionPairs,subst_jetActionRow]
  ipra_elim row at j with [hj] using [jetActionRow,subst_scalarVector,subst_monicMul,subst_entry]

private theorem combine (q F R S a X b V : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] scalarVector q F a (monicMul q F R S X (scalarVector q F b V)) ≐
      scalarVector q F (a*b) (monicMul q F R S X V) :=
  (scalar_right_congr _ _ _ (monic_scalar_right _ _ _ _ _ _ _ hq hF)).eqTrans
    (scalar_vector_multiply _ _ _ _ _ hq)

private theorem cross_entries (q F R S A B m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (crossBody jetEntry jetEntry) i (crossData q F R S A B m) ≐
      monicMul q F R S (entry A i) (entry B (monus m i)) :=
  (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _))

private theorem cauchy_action (q F R S N a X b A B C D m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] jetActionPairs q F R S N a X b A B C D) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] scalarVector q F a (monicMul q F R S X (scalarVector q F b
      (cauchy jetEntry jetEntry q F R S A B m))) ≐ cauchy jetEntry jetEntry q F R S C D m := by
  refine (combine _ _ _ _ _ _ _ _ hq hF).eqTrans (fold_action _ _ _ _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] with [hq,hF,h,hm] using [subst_crossData,subst_jetActionPairs]
  ipra_scope i sh Δ shifting [q,F,R,S,m]
  have first := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have last := lt_of_le_of_lt (Common.monus_le_self m' i) hm
  refine (scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (.eqRefl _)
    (cross_entries _ _ _ _ _ _ _ _))).eqTrans (Prf.eqTrans ?_ (cross_entries _ _ _ _ _ _ _ _).eqSymm)
  exact (combine _ _ _ _ _ _ _ _ hq hF).eqSymm.eqTrans (pair_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ h first last)

theorem jet_mul_action (q F R S N a X b A B C D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] jetActionPairs q F R S N a X b A B C D) :
    Γ ⊢[PRAAx] jetScale q F N a (jetAct q F R S N X (jetScale q F N b (jetMul q F R S N A B))) ≐
      jetMul q F R S N C D := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq,hF,h] using [subst_jetActionPairs,subst_jetScaleData,subst_jetAct,
    subst_jetScale,subst_jetMul,subst_productData]
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (product_at _ _ _ _ _ _ _ _ _).eqSymm)
  ipra_rw [jet_act_at _ _ _ _ _ _ _ _ hm,jet_scale_at _ _ _ _ _ _ hm,
    jet_mul_at _ _ _ _ _ _ _ _ hm] using [subst_scalarVector,subst_monicMul]
  exact cauchy_action _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF h hm

#print axioms subst_jetActionRow
#print axioms subst_jetActionPairs
#print axioms jet_mul_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
