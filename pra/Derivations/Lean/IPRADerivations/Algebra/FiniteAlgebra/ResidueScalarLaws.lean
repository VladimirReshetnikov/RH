import IPRADerivations.Algebra.FiniteAlgebra.ResidueAdditionLaws
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Scalar action on residue vectors

The coordinate relation works with any representatives of the inputs.
For the explicit vector codes both distributive laws are exact equalities. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at scaledCoordinates subst_scaledCoordinates)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_entry (q F c X Y l : PTm n) (h : Γ ⊢[PRAAx] scaledCoordinates q F c X Y)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry Y l ≐ rem (c * entry X l) q := by
  ipra_elim h at l with [hl] using [scaledCoordinates,subst_entry]

theorem scale_sum (q F c X U Y V : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hx : Γ ⊢[PRAAx] scaledCoordinates q F c X U)
    (hy : Γ ⊢[PRAAx] scaledCoordinates q F c Y V) :
    Γ ⊢[PRAAx] scaledCoordinates q F c (sumVector q F X Y) (sumVector q F U V) := by
  unfold scaledCoordinates
  ipra_enter [hl] with [hq,hx,hy] using [subst_sumVector,subst_scaledCoordinates,subst_entry]
  have pos := Common.pos_of_one_le hq
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans ?_
  refine (rem_add_congr pos (rem_eq_of_eq_rem pos (scale_entry _ _ _ _ _ _ hx hl))
    (rem_eq_of_eq_rem pos (scale_entry _ _ _ _ _ _ hy hl))).eqTrans ?_
  refine Prf.eqTrans ?_ (rem_mul_congr pos (.eqRefl _)
    (rem_eq_of_eq_rem pos (sum_vector_at _ _ _ _ _ hl))).eqSymm
  exact congrAp2 remF (mul_add _ _ _).eqSymm (.eqRefl _)

theorem empty_add_empty (q F : PTm n) :
    Γ ⊢[PRAAx] sumVector q F (digitRows q F zero) (digitRows q F zero) ≐ digitRows q F zero := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_sumVector,subst_digitRows]
  ipra_scope l sh Δ shifting [q,F]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates q' F') hl
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ z.eqSymm)
  exact (congrAp2 remF ((congrAdd z z).eqTrans (zero_add _)) (.eqRefl _)).eqTrans (rem_zero _)

theorem scalar_zero_vec (q F a : PTm n) :
    Γ ⊢[PRAAx] scalarVector q F a (digitRows q F zero) ≐ digitRows q F zero := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_scalarVector,subst_digitRows]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates (Syn.shift q) _) hl
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans ?_
  exact (congrAp2 remF (mul_eq_zero_of_right z) (.eqRefl _)).eqTrans ((rem_zero _).eqTrans z.eqSymm)

theorem scalar_sum_vec (q F a A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarVector q F a (sumVector q F A B) ≐
      sumVector q F (scalarVector q F a A) (scalarVector q F a B) := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_scalarVector,subst_sumVector]
  ipra_scope l sh Δ shifting [q,F,a,A,B]
  have step := scale_sum q' F' a' A' _ B' _ hq
    (scalar_vector_coordinates _ _ _ _) (scalar_vector_coordinates _ _ _ _)
  exact (scalar_vector_at _ _ _ _ _ hl).eqTrans (scale_entry _ _ _ _ _ _ step hl).eqSymm

theorem scalar_add_vec (q F a b A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarVector q F (a+b) A ≐
      sumVector q F (scalarVector q F a A) (scalarVector q F b A) := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_scalarVector,subst_sumVector]
  ipra_scope l sh Δ shifting [q,F,a,b,A]
  have pos := Common.pos_of_one_le hq
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans ((congrAp2 remF (add_mul _ _ _) (.eqRefl _)).eqTrans ?_)
  exact ((sum_vector_at _ _ _ _ _ hl).eqTrans (rem_add_congr pos
    (rem_eq_of_eq_rem pos (scalar_vector_at q' F' a' A' l hl))
    (rem_eq_of_eq_rem pos (scalar_vector_at q' F' b' A' l hl)))).eqSymm

theorem scalar_vector_dvd (p F a V : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] dvd p a) :
    Γ ⊢[PRAAx] scalarVector p F a V ≐ digitRows p F zero := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,h] using [subst_scalarVector,subst_digitRows,dvd]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates (Syn.shift p) _) hl
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ z.eqSymm)
  exact dvd_mul' (Common.pos_of_one_le hp) _ h

theorem scaled_sum_step (q F c X Y l z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l F)
    (h : Γ ⊢[PRAAx] entry (scalarVector q F c X) l ≐ rem z q) :
    Γ ⊢[PRAAx] entry (scalarVector q F c (sumVector q F X Y)) l ≐
      rem (z + entry (scalarVector q F c Y) l) q := by
  have pos := Common.pos_of_one_le hq
  refine (entry_congr (scalar_sum_vec q F c X Y hq) (.eqRefl l)).eqTrans ?_
  exact (sum_vector_at _ _ _ _ _ hl).eqTrans (rem_add_congr pos (rem_eq_of_eq_rem pos h) (.eqRefl _))

#print axioms scaled_sum_step
#print axioms scale_entry
#print axioms scale_sum
#print axioms scalar_add_vec
#print axioms scalar_sum_vec
#print axioms empty_add_empty
#print axioms scalar_zero_vec
#print axioms scalar_vector_dvd

end LeanProofs.IPRA.Algebra.FiniteAlgebra
