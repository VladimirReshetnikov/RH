import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullHom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution
import IPRADerivations.Algebra.FiniteSeries.MapLinearForm

/-! # Project a linear form without changing the word addresses

Apply a coefficient map to the entries of a single row.
The variables are monomials with unit coefficient in both presentations. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem map_network_rows (f : PTm 2) (q F R S p J r t x d L P M h j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r t x)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 f (entry (Syn.shift (entry P h)) (var 0)) (Syn.shift x) ≐
        entry (Syn.shift (entry M j)) (var 0))) :
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x (networkForm q F R S d L P h) ≐
      networkForm p J r t d L M j := by
  refine map_linear_form f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom row ?_
  ipra_enter [hu] with [hq,hp,hF,hR,hJ,hr,hom] using
    [subst_coeffHom,subst_variableTable,subst_wordLength,subst_jetMap,pw]
  ipra_scope u sh Δ shifting [q,F,R,S,p,J,r,t,d,L]
  have src := (variable_at q' F' d' L' u hu).eqTrans
    (packed_variable_unit _ _ R' S' _ _ _ hq hF hR)
  have dst := (variable_at p' J' d' L' u hu).eqTrans
    (packed_variable_unit _ _ r' t' _ _ _ hp hJ hr)
  refine (jet_map_congr f _ _ src).eqTrans (Prf.eqTrans ?_ dst.eqSymm)
  exact (jet_map_monomial f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_monomial_congr _ _ _ (.eqRefl _) hom.andE₂.andE₁)

theorem map_network_form (f : PTm 2) (q F R S p J r t x d L P M h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r t x)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 f (entry (Syn.shift (entry P h)) (var 0)) (Syn.shift x) ≐
        entry (Syn.shift (entry M h)) (var 0))) :
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x (networkForm q F R S d L P h) ≐
      networkForm p J r t d L M h :=
  map_network_rows f q F R S p J r t x d L P M h h hq hp hF hR hJ hr hom row

def residueRow (p F L P M h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    scalarVector (Syn.shift p) (Syn.shift F) one (entry (entry (Syn.shift P) (Syn.shift h)) (var 0)) ≐
      entry (entry (Syn.shift M) (Syn.shift h)) (var 0))
ipra_subst residueRow [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_scalarVector]

theorem full_form (q p F R S t d L P M h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (row : Γ ⊢[PRAAx] residueRow p F L P M h) :
    Γ ⊢[PRAAx] projectJet p F (wordLength d L) (networkForm q F R S d L P h) ≐
      networkForm p F (residueRelation q p F R) t d L M h := by
  refine map_network_form projectBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hp hF hR hF
    (residue_relation_lt _ _ _ _ (le_trans Common.one_le_two hp))
    (full_hom q p F R S t hq hp hd hF hR) ?_
  ipra_enter [hu] using [subst_entry,subst_inst2]
  exact (project_body _ _ _).eqTrans (row.allOpen.wk.impE hu)

#print axioms map_network_rows
#print axioms map_network_form
#print axioms full_form

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
