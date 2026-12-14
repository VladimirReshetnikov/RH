import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.Algebra.FiniteSeries.WeightedMap

/-! Compare weighted sums after shortening the coefficient vectors.

Only zero, addition and natural scaling need to commute with projection.
The two sources can use unrelated multiplication laws. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_jet_zero (p q D I N : PTm n) (hD : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] projectJet p I N (jetZero q D N) ≐ jetZero p I N := by
  refine sequence_congr_bounded (jetMapBody projectBody) (var 1) _ _ _ ?_
  ipra_enter [hi] with [hD] using [subst_jetZero,Coefficients.subst_coeffZero]
  refine (jet_map_body projectBody _ _ _).eqTrans ?_
  refine (congrInst2 projectBody (jet_zero_at _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact (project_body _ _ _).eqTrans (project_zero _ _ _ _ hD)

theorem project_jet_add (p q D I N A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hD : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] projectJet p I N (jetAdd q D N A B) ≐
      jetAdd p I N (projectJet p I N A) (projectJet p I N B) := by
  refine sequence_congr_bounded (jetMapBody projectBody) jetAddBody _ _ _ ?_
  ipra_enter [hi] with [hp,hq,hd,hD] using [dvd,subst_jetAdd,subst_jetAddData,subst_projectJet]
  refine (jet_map_body projectBody _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  refine (congrInst2 projectBody (jet_add_at _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  refine (project_body _ _ _).eqTrans ?_
  exact (project_sum _ _ _ _ _ _ hp hq hd hD).eqTrans
    (sum_congr _ _ (project_jet_at _ _ _ _ _ hi).eqSymm (project_jet_at _ _ _ _ _ hi).eqSymm)

theorem project_jet_scale (p q D I N a A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hD : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] projectJet p I N (jetScale q D N a A) ≐
      jetScale p I N a (projectJet p I N A) := by
  refine jet_map_scale projectBody q D p I (pairT p I) N a A ?_
  unfold homScale
  ipra_enter with [hp,hq,hd,hD] using [dvd]
  refine (project_body _ _ _).eqTrans ?_
  exact (project_scale _ _ _ _ _ _ hp hq hd hD).eqTrans
    (scalar_right_congr _ _ _ (project_body _ _ _).eqSymm)

private theorem project_weighted_step (f : PTm 2) (p q D I N H W x : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hD : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] projectJet p I N (weightedSum f q D N (succ H) W x) ≐
      jetAdd p I N (projectJet p I N (weightedSum f q D N H W x))
        (jetScale p I N (entry W H) (projectJet p I N (inst2 f H x))) := by
  refine (jet_map_congr _ _ _ (weighted_sum_succ f _ _ _ _ _ _)).eqTrans ?_
  refine (project_jet_add _ _ _ _ _ _ _ hp hq hd hD).eqTrans ?_
  exact jet_add_congr _ _ _ (.eqRefl _) (project_jet_scale _ _ _ _ _ _ _ hp hq hd hD)

theorem project_weighted_match (f g : PTm 2) (p I q D Q F N H W x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hdiv : Γ ⊢[PRAAx] dvd p Q)
    (hD : Γ ⊢[PRAAx] le I D) (hF : Γ ⊢[PRAAx] le I F)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      projectJet (Syn.shift p) (Syn.shift I) (Syn.shift N) (inst2 f (var 0) (Syn.shift x)) ≐
      projectJet (Syn.shift p) (Syn.shift I) (Syn.shift N) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] projectJet p I N (weightedSum f q D N H W x) ≐
      projectJet p I N (weightedSum g Q F N H W y) := by
  ipra_induct_upto H using [subst_projectJet,subst_weightedSum]
  · ipra_rw [weighted_sum_zero f,weighted_sum_zero g] using [subst_projectJet]
    exact (project_jet_zero _ _ _ _ _ hD).eqTrans (project_jet_zero _ _ _ _ _ hF).eqSymm
  · ipra_step [ih,hi] with [hp,hq,hQ,hd,hdiv,hD,hF] using [dvd,subst_projectJet,subst_weightedSum]
    refine (project_weighted_step f _ _ _ _ _ _ _ _ hp hq hd hD).eqTrans ?_
    refine Prf.eqTrans ?_ (project_weighted_step g _ _ _ _ _ _ _ _ hp hQ hdiv hF).eqSymm
    exact jet_add_congr _ _ _ ih (jet_scale_congr _ _ _ (.eqRefl _) (rows.allOpen.wk2.impE hi))

#print axioms project_jet_zero
#print axioms project_jet_add
#print axioms project_jet_scale
#print axioms project_weighted_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
