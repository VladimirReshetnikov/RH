import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicLiftAgreement
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjection

/-! # Packing and projecting residue coordinates

Equality of packed words detects equality of each initial projection.
The modulus may be any positive natural number. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicWordLift (lift_monic_word_self)
open HeckeColengthSelectedDeterminant (residueWordVector)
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

theorem eq_of_pack_eq (p d X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (eq : Γ ⊢[PRAAx] packResidueVector p d X ≐ packResidueVector p d Y)
    (hx : Γ ⊢[PRAAx] scalarVector p d one X ≐ X)
    (hy : Γ ⊢[PRAAx] scalarVector p d one Y ≐ Y) : Γ ⊢[PRAAx] X ≐ Y :=
  hx.eqSymm.eqTrans ((project_eq_of_pack_eq p d d X Y hp (le_refl _) eq).eqTrans hy)

/-- Decoding and repacking a bounded word in its own base recovers it. -/
theorem pack_bounded_word (p d W : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hw : Γ ⊢[PRAAx] lt W (pw p d)) :
    Γ ⊢[PRAAx] packResidueVector p d (residueWordVector p d W) ≐ W :=
  (residue_relation_eq_lift p p d W hp).eqTrans (lift_monic_word_self p d W hp hw)

#print axioms project_eq_of_pack_eq
#print axioms eq_of_pack_eq
#print axioms pack_bounded_word

end LeanProofs.IPRA.Algebra.FiniteAlgebra
