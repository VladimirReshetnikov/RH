import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerCancellation
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjection

/-! # Projection and the top digit of a residue vector

A nonzero scalar smaller than the modulus can be cancelled at
the cost of projecting to the first digit. Conversely, agreement
modulo p gives agreement after multiplication by q / p modulo q,
provided all coordinates were compared. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq)
open Primes (prime)
open Fermat (subst_prime)
open PrimePowerCancellation (cancel_small_scalar)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packet_scalar_cancel (p k D I c A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (small : Γ ⊢[PRAAx] lt c (pw p k))
    (hi : Γ ⊢[PRAAx] le I D)
    (eq : Γ ⊢[PRAAx] scalarVector (pw p k) D c A ≐ scalarVector (pw p k) D c B) :
    Γ ⊢[PRAAx] scalarVector p I one A ≐ scalarVector p I one B := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hc,small,hi,eq] using [subst_prime,subst_scalarVector,subst_entry,pw]
  ipra_scope l sh Δ shifting [p,k,D,c,A,B]
  have high := lt_of_lt_of_le hl hi
  refine (project_at _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (project_at _ _ _ _ hl).eqSymm)
  refine cancel_small_scalar p' k' c' _ _ hp hc small ?_
  exact (scalar_vector_at (pw p' k') D' c' A' l high).eqSymm.eqTrans
    ((entry_congr eq (.eqRefl _)).eqTrans (scalar_vector_at (pw p' k') D' c' B' l high))

theorem scale_rem_of_residue (p q t x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (split : Γ ⊢[PRAAx] q ≐ t*p) (eq : Γ ⊢[PRAAx] rem x p ≐ rem y p) :
    Γ ⊢[PRAAx] rem (t*x) q ≐ rem (t*y) q := by
  have cut (a : PTm n) := (div_mod_at (x := a) (Common.pos_of_one_le hp)).andE₁
  refine rem_eq_of_eq (Common.pos_of_one_le hq) (k₁ := quo y p) (k₂ := quo x p) ?_
  refine (congrAdd (congrMul (.eqRefl t) (cut x)) (congrMul split (.eqRefl _))).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAdd (congrMul (.eqRefl t) (cut y)) (congrMul split (.eqRefl _))).eqSymm
  ipra_rw [eq]
  ipra_ring

theorem scale_of_project_eq (p q t D A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (split : Γ ⊢[PRAAx] q ≐ t*p)
    (eq : Γ ⊢[PRAAx] scalarVector p D one A ≐ scalarVector p D one B) :
    Γ ⊢[PRAAx] scalarVector q D t A ≐ scalarVector q D t B := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hp,hq,split,eq] using [subst_scalarVector,subst_entry]
  refine (scalar_vector_at _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_
    (scalar_vector_at _ _ _ _ _ hi).eqSymm)
  exact scale_rem_of_residue _ _ _ _ _ hp hq split ((project_at _ _ _ _ hi).eqSymm.eqTrans
    ((entry_congr eq (.eqRefl _)).eqTrans (project_at _ _ _ _ hi)))

#print axioms packet_scalar_cancel
#print axioms scale_rem_of_residue
#print axioms scale_of_project_eq

end LeanProofs.IPRA.Algebra.FiniteAlgebra
