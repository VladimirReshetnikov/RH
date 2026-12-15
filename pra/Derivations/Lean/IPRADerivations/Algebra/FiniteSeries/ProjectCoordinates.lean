import IPRADerivations.Algebra.FiniteSeries.JetMap
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjection

/-! # Reduce a series to a prefix of its residue coordinates

At the same modulus, projecting first to any intermediate width
gives the same result as projecting directly to the shortest width. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projectBody : PTm 2 :=
  scalarVector (fstT (var 1)) (sndT (var 1)) one (var 0)

theorem project_body (p I A : PTm n) :
    Γ ⊢[PRAAx] inst2 projectBody A (pairT p I) ≐ scalarVector p I one A := by
  ipra_eval [projectBody,subst_scalarVector]

def projectJet (p I N A : PTm n) := jetMap projectBody N (pairT p I) A
ipra_subst projectJet [subst_jetMap]

theorem project_jet_at (p I N A j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (projectJet p I N A) j ≐ scalarVector p I one (entry A j) :=
  (jet_map_at _ _ _ _ _ hj).eqTrans (project_body _ _ _)

theorem shrink_scalar (p F I V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hF : Γ ⊢[PRAAx] le I F) :
    Γ ⊢[PRAAx] scalarVector p I one (scalarVector p F one V) ≐ scalarVector p I one V := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [hp,hF] using [subst_scalarVector,subst_entry]
  refine (project_at _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (project_at _ _ _ _ hj).eqSymm)
  exact rem_eq_of_eq_rem (Common.pos_of_one_le hp) (project_at _ _ _ _ (lt_of_lt_of_le hj hF))

theorem scalar_coordinate_congr (p F a : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] scalarVector p F a A ≐ scalarVector p F a B := by
  ipra_rw [h] using [subst_scalarVector]

#print axioms project_body
#print axioms project_jet_at
#print axioms shrink_scalar
#print axioms scalar_coordinate_congr

end LeanProofs.IPRA.Algebra.FiniteSeries
