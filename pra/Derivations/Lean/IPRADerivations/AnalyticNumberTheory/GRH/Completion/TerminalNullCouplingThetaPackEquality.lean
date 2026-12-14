import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectVector

/-! Packing remembers precisely the reduced entries. Its equality
therefore suffices for any initial projection and for reduced vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_eq_of_pack_eq (p F I X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hI : Γ ⊢[PRAAx] le I F)
    (eq : Γ ⊢[PRAAx] packResidueVector p F X ≐ packResidueVector p F Y) :
    Γ ⊢[PRAAx] scalarVector p I one X ≐ scalarVector p I one Y := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hp,hI,eq] using [subst_scalarVector,subst_entry,subst_packResidueVector]
  have live := lt_of_lt_of_le hi hI
  refine (project_at _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (project_at _ _ _ _ hi).eqSymm)
  exact (pack_residue_vector_at _ _ _ _ hp live).eqSymm.eqTrans
    ((digit_congr (.eqRefl _) eq (.eqRefl _)).eqTrans (pack_residue_vector_at _ _ _ _ hp live))

theorem scalar_eq_of_pack_eq (p F X Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (_hF : Γ ⊢[PRAAx] le one F)
    (eq : Γ ⊢[PRAAx] packResidueVector p F X ≐ packResidueVector p F Y) :
    Γ ⊢[PRAAx] scalarVector p F one X ≐ scalarVector p F one Y :=
  project_eq_of_pack_eq _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) (le_refl _) eq

theorem monic_eq_of_pack_eq (p F X Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F)
    (eq : Γ ⊢[PRAAx] packResidueVector p F X ≐ packResidueVector p F Y)
    (hx : Γ ⊢[PRAAx] scalarVector p F one X ≐ X) (hy : Γ ⊢[PRAAx] scalarVector p F one Y ≐ Y) :
    Γ ⊢[PRAAx] X ≐ Y :=
  hx.eqSymm.eqTrans ((scalar_eq_of_pack_eq _ _ _ _ hp hF eq).eqTrans hy)

#print axioms project_eq_of_pack_eq
#print axioms scalar_eq_of_pack_eq
#print axioms monic_eq_of_pack_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
