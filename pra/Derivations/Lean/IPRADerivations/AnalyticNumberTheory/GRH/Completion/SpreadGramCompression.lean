import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMatrixCompression

/-! The squared Frobenius norms of the two Gram matrices agree by
cyclicity of the trace. On the row Gram matrix, projection of the
columns becomes orthogonal compression on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixCompression

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadMatrixTrace (same row chain pre post flip trace_eq assoc reverse_product cyclic)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at involution conjugate_product
  gram subst_gram cross)
open SpreadProjectionPairing (orthogonal pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowGram (A M N : PTm n) := rightMap A (adjoint A M N) M N M

ipra_subst rowGram

theorem row_star (A M N : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (rowGram A M N) M M) (rowGram A M N) M M := by
  unfold same
  ipra_enter [hi] using [subst_adjoint,subst_rowGram]
  unfold row
  ipra_enter [hj] with [hi] using [subst_adjoint,subst_rowGram]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans (cross _ _ _ _ _ _ _ hj hi)

theorem column_star (A M N : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (gram A M N) N N) (gram A M N) N N := by
  unfold same
  ipra_enter [hi] using [subst_adjoint,subst_gram]
  unfold row
  ipra_enter [hj] with [hi] using [subst_adjoint,subst_gram]
  let B := Syn.shift (Syn.shift A)
  refine (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((conjugate_product (adjoint B _ _) B _ _ _ _ _ hj hi).eqTrans
      ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
        (Prf.eqTrans ?_ (right_map_cell (adjoint B _ _) B _ _ _ _ _ hi hj).eqSymm)))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hj] using [subst_scalarData,subst_adjoint]
  have e := (adjoint_at (adjoint (Syn.shift B) _ _) _ _ _ _ hj ht).eqTrans
    ((point_congr (adjoint_at _ _ _ _ _ ht hj)).eqTrans (involution _))
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans
    ((qmul_recode_right _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

theorem exchange (A M N : PTm n) :
    Γ ⊢[PRAAx] energy (gram A M N) N N ≐ energy (rowGram A M N) M M := by
  let B := adjoint A M N
  let C := rowGram A M N
  let D := gram A M N
  have l := chain (post D N (column_star (Γ := Γ) A M N)) (assoc B A D N M N N)
  have r := chain (post B M (flip (assoc (Γ := Γ) A B A M N M N))) (assoc C A B M M N M)
  exact (trace_eq l).eqTrans ((cyclic B _ N M).eqTrans
    ((trace_eq r).eqTrans (trace_eq (post C M (row_star A M N))).eqSymm))

theorem projected_rows (P A M N : PTm n) (hp : Γ ⊢[PRAAx] orthogonal P M) :
    Γ ⊢[PRAAx] same (rowGram (rightMap P A M M N) M N)
      (project P (rowGram A M N) P M M) M M := by
  let B := adjoint A M N
  let C := rightMap P A M M N
  have e := chain (reverse_product P A M M N) (pre B N hp.andE₁)
  exact chain (pre C M e) (chain (flip (assoc C B P M N M M))
    (post P M (assoc P A B M M N M)))

theorem contracted (P A M N : PTm n) (hp : Γ ⊢[PRAAx] orthogonal P M) :
    Γ ⊢[PRAAx] positive (qsub (energy (gram A M N) N N)
      (energy (gram (rightMap P A M M N) M N) N N)) := by
  have h := (exchange (rightMap P A M M N) M N).eqTrans (energy_eq (projected_rows P A M N hp))
  refine positive_congr ?_ (contraction P P (rowGram A M N) M M hp hp)
  ipra_rw [exchange A M N,h] using [subst_qsub]

#print axioms contracted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixCompression
