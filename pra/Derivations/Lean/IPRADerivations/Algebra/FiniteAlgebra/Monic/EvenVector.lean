import IPRADerivations.Algebra.FiniteAlgebra.Monic.PowerBasis
import IPRADerivations.Algebra.FiniteAlgebra.ResidueZeroFold
import IPRADerivations.Core.Parity
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics

/-! Even coefficients of a packed polynomial in the quadratic extension. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthSelectedDeterminant (residue_word_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem doubled_degree (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le two (two*D) :=
  le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two hD)

def evenRows : PTm 2 := entry (var 1) (two * var 0)
def evenVector (D A : PTm n) := sequence evenRows D A
ipra_subst evenVector [subst_sequence]

theorem even_vector_at (D A j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (evenVector D A) j ≐ entry A (two*j) := by
  refine (sequence_decode evenRows hj).eqTrans ?_
  ipra_eval [evenRows,subst_entry]

theorem even_vector_zero (q D : PTm n) :
    Γ ⊢[PRAAx] evenVector D (digitRows q (two*D) zero) ≐ digitRows q D zero := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] using [subst_evenVector,subst_digitRows,subst_entry]
  ipra_scope j sh Δ shifting [q,D]
  refine (even_vector_at _ _ _ hj).eqTrans ?_
  exact (zero_coordinates_at _ _ _ (packed_zero_coordinates q' (two*D'))
    (Order.mul_lt_mul_left Common.one_le_two hj)).eqTrans
    (zero_coordinates_at _ _ _ (packed_zero_coordinates q' D') hj).eqSymm

theorem even_vector_add (q D A B : PTm n) :
    Γ ⊢[PRAAx] evenVector D (sumVector q (two*D) A B) ≐
      sumVector q D (evenVector D A) (evenVector D B) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] using [subst_evenVector,subst_sumVector,subst_entry]
  refine (even_vector_at _ _ _ hj).eqTrans
    ((sum_vector_at _ _ _ _ _ (Order.mul_lt_mul_left Common.one_le_two hj)).eqTrans
      (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hj).eqSymm))
  exact congrAp2 remF (congrAdd (even_vector_at _ _ _ hj).eqSymm
    (even_vector_at _ _ _ hj).eqSymm) (.eqRefl _)

theorem even_vector_scale (q D a A : PTm n) :
    Γ ⊢[PRAAx] evenVector D (scalarVector q (two*D) a A) ≐
      scalarVector q D a (evenVector D A) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] using [subst_evenVector,subst_scalarVector,subst_entry]
  refine (even_vector_at _ _ _ hj).eqTrans
    ((scalar_vector_at _ _ _ _ _ (Order.mul_lt_mul_left Common.one_le_two hj)).eqTrans
      (Prf.eqTrans ?_ (scalar_vector_at _ _ _ _ _ hj).eqSymm))
  exact congrAp2 remF (congrMul (.eqRefl _) (even_vector_at _ _ _ hj).eqSymm) (.eqRefl _)

private theorem even_basis_at (q D i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (evenVector D (basis q (two*D) i)) j ≐ eqb (two*j) i :=
  (even_vector_at _ _ _ hj).eqTrans ((residue_word_vector_at _ _ _ _
    (Order.mul_lt_mul_left Common.one_le_two hj)).eqTrans (power_digit _ _ _ hq))

theorem even_vector_basis (q D i : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] evenVector D (basis q (two*D) (two*i)) ≐ basis q D i := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [hq] using [subst_evenVector,subst_basis,subst_entry]
  ipra_scope j sh Δ shifting [i]
  refine (even_basis_at _ _ _ _ hq hj).eqTrans (Prf.eqTrans ?_
    ((residue_word_vector_at _ _ _ _ hj).eqTrans (power_digit _ _ _ hq)).eqSymm)
  ipra_cases (eq_or_ne j i') as [yes,no]
  · exact (eqb_of_eq (congrMul (.eqRefl _) yes)).eqTrans (eqb_of_eq yes).eqSymm
  · refine (eqb_of_ne ?_).eqTrans (eqb_of_ne no).eqSymm
    exact .impI (no.wk.impE (Common.two_mul_cancel .hyp0))

theorem even_vector_odd (q D i : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] evenVector D (basis q (two*D) (two*i+one)) ≐ digitRows q D zero := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [hq] using [subst_evenVector,subst_basis,subst_digitRows,subst_entry]
  ipra_scope j sh Δ shifting [q,D]
  refine (even_basis_at _ _ _ _ hq hj).eqTrans
    (Prf.eqTrans ?_ (zero_coordinates_at _ _ _ (packed_zero_coordinates q' D') hj).eqSymm)
  exact eqb_of_ne (.impI (even_ne_odd _ .hyp0))

#print axioms doubled_degree
#print axioms even_vector_at
#print axioms even_vector_zero
#print axioms even_vector_add
#print axioms even_vector_scale
#print axioms even_vector_basis
#print axioms even_vector_odd

end LeanProofs.IPRA.Algebra.FiniteAlgebra
