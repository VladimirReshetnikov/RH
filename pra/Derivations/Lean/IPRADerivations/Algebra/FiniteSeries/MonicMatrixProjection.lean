import IPRADerivations.Algebra.FiniteSeries.MonicVariables
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection

/-! # Project a matrix row at full width

The linear form keeps the original word addresses. The change of
modulus carries the defining polynomial to its residue relation. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residueRow (p F L P M h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    scalarVector (Syn.shift p) (Syn.shift F) one (entry (entry (Syn.shift P) (Syn.shift h)) (var 0)) ≐
      entry (entry (Syn.shift M) (Syn.shift h)) (var 0))
ipra_subst residueRow [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_scalarVector]

def residueMatrix (p F H L P M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    residueRow (Syn.shift p) (Syn.shift F) (Syn.shift L) (Syn.shift P) (Syn.shift M) (var 0))
ipra_subst residueMatrix [Syn.subst_shift,Syn.shift_subst,subst_residueRow]

variable [Coefficients] [MonicCoefficients]

theorem map_network_rows (f : PTm 2) (q F R S p J r t x d L P M h j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r t x)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 f (entry (Syn.shift (entry P h)) (var 0)) (Syn.shift x) ≐
        entry (Syn.shift (entry M j)) (var 0))) :
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x (networkForm q F R S d L P h) ≐
      networkForm p J r t d L M j :=
  map_matrix_rows f q F R S p J r t x d L P M h j (monic_same_unit q F R S hq hF hR)
    (monic_same_unit p J r t hp hJ hr) hom row

variable [CoordinateCoefficients] [PackedMonicCoefficients]

theorem full_form (q p F R S t d L P M h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (row : Γ ⊢[PRAAx] residueRow p F L P M h) :
    Γ ⊢[PRAAx] projectJet p F (wordLength d L) (networkForm q F R S d L P h) ≐
      networkForm p F (residueRelation q p F R) t d L M h := by
  refine map_network_rows projectBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hp hF hR hF
    (residue_relation_lt _ _ _ _ (le_trans Common.one_le_two hp))
    (PackedMonicCoefficients.full_hom q p F R S t hq hp hd hF hR) ?_
  ipra_enter [hu] using [subst_entry,subst_inst2]
  exact (project_body _ _ _).eqTrans (row.allOpen.wk.impE hu)

#print axioms map_network_rows
#print axioms full_form

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
