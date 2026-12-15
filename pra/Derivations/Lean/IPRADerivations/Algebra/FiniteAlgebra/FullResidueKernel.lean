import IPRADerivations.Algebra.FiniteAlgebra.ResidueKernel

/-! # Dividing a difference at full residue width

At full width the remainder of the coordinatewise division vanishes
in every position. Neither input vector needs to be normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem full_kernel_decomposition (Q p D A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p Q)
    (same : Γ ⊢[PRAAx] scalarVector p D one A ≐ scalarVector p D one B) :
    Γ ⊢[PRAAx] scalarVector Q D one A ≐
      sumVector Q D B (scalarVector Q D p (kernelQuotient Q p D A B)) := by
  refine (kernel_decomposition Q p D A B hQ hp).eqTrans ?_
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hQ,hp,hd,same] using
    [subst_scalarVector,subst_sumVector,subst_kernelQuotient,subst_kernelTail,dvd]
  ipra_scope l sh Δ shifting [Q,p,D,A,B]
  have tail := kernel_tail_zero Q' p' D' D' A' B' l hQ hp hd (le_refl _) same hl
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans ?_
  have row := sum_vector_at Q' D' B' (scalarVector Q' D' p' (kernelQuotient Q' p' D' A' B')) l hl
  refine (congrAp2 remF (congrAdd row tail) (.eqRefl _)).eqTrans ?_
  exact (congrAp2 remF (add_zero _) (.eqRefl _)).eqTrans
    ((Division.rem_idempotent (Common.pos_of_one_le hQ)).eqTrans row.eqSymm)

#print axioms full_kernel_decomposition

end LeanProofs.IPRA.Algebra.FiniteAlgebra
