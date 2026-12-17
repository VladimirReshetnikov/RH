import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates

/-! # Reducing modulo a multiple first

`shrink_scalar` says that, at one modulus, projecting to an intermediate width
first does not change the projection. Here the intermediate reduction is taken
at a multiple `Q = p·M` of the modulus: reducing a vector modulo `Q` and then
modulo `p` is reducing it modulo `p` (`shrink_scalar_modulus`). For series:
the projection of the image of a jet under the reduction modulo `Q` is the
projection of the jet (`project_jet_modulus_at`). -/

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

/-- Reduction modulo `Q = p·M` at width `F`, then modulo `p` at width `I ≤ F`, is reduction
modulo `p` at width `I`. -/
theorem shrink_scalar_modulus (p Q F I V M : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hQ : Γ ⊢[PRAAx] le one Q) (factor : Γ ⊢[PRAAx] Q ≐ p * M) (hF : Γ ⊢[PRAAx] le I F) :
    Γ ⊢[PRAAx] scalarVector p I one (scalarVector Q F one V) ≐ scalarVector p I one V := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [hp,hQ,factor,hF] using [subst_scalarVector,subst_entry]
  refine (project_at _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (project_at _ _ _ _ hj).eqSymm)
  exact (congrAp2 remF (project_at _ _ _ _ (lt_of_lt_of_le hj hF)) (.eqRefl _)).eqTrans
    (Division.rem_rem_of_mul (Common.pos_of_one_le hp) (Common.pos_of_one_le hQ) factor)

/-- The projection modulo `p` of the reduction modulo `Q = p·M` of a jet is the projection of the
jet, entry by entry. -/
theorem project_jet_modulus_at (p Q F I N A M i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hQ : Γ ⊢[PRAAx] le one Q) (factor : Γ ⊢[PRAAx] Q ≐ p * M) (hF : Γ ⊢[PRAAx] le I F)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (projectJet p I N (jetMap projectBody N (pairT Q F) A)) i ≐
      entry (projectJet p I N A) i :=
  (project_jet_at p I N _ i hi).eqTrans
    ((scalar_coordinate_congr p I one ((jet_map_at projectBody N (pairT Q F) A i hi).eqTrans
        (project_body Q F (entry A i)))).eqTrans
      ((shrink_scalar_modulus p Q F I (entry A i) M hp hQ factor hF).eqTrans
        (project_jet_at p I N A i hi).eqSymm))

#print axioms shrink_scalar_modulus
#print axioms project_jet_modulus_at

end LeanProofs.IPRA.Algebra.FiniteSeries
