import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixGap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEntryHeight
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # Propagating a fractional entry bound through multiplication

The left matrix has entry bound J/T, the right matrix has integral
entry bound H. Keeping the same denominator T is useful when the
right matrix is fixed before choosing an approximation. -/

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 19700

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open RationalGaussianEmbedding (embed subst_embed)
open RationalRowSpanGaussianEmbedding (matrix_lookup subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E X Y r b s J H T i j : PTm n}

theorem smallEntries_height (X b s : PTm n) :
    Γ ⊢[PRAAx] smallEntries X b s (RationalEntryHeight.height X b s) one := by
  unfold smallEntries smallRow
  ipra_enter [hi,hj] using [RationalEntryHeight.subst_height,subst_cell,subst_embed,subst_bounded]
  exact RationalEntryHeight.entry _ _ _ hi hj

theorem smallEntries_mul_at (hT : Γ ⊢[PRAAx] le one T)
    (he : Γ ⊢[PRAAx] smallEntries E r b J T) (hx : Γ ⊢[PRAAx] smallEntries X b s H one)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] bounded (embed (cell (matMul E X r b s) i j)) (b*(J*H)) T := by
  refine bound_congr (matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold scalarDot
  ipra_qsum_bound (J*H) T [hu] with [hi,hj,he,hx,hT] using [subst_scalarData,subst_matrix,subst_smallEntries]
  have l := bound_congr (matrix_lookup _ _ _ _ _ hi hu).eqSymm (.eqRefl _) (.eqRefl _)
    (smallEntries_at he hi hu)
  have r := bound_congr (matrix_lookup _ _ _ _ _ hu hj).eqSymm (.eqRefl _) (.eqRefl _)
    (smallEntries_at hx hu hj)
  exact bound_congr (scalar_body_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_right hT l r)

theorem smallEntries_mul (hT : Γ ⊢[PRAAx] le one T)
    (he : Γ ⊢[PRAAx] smallEntries E r b J T) (hx : Γ ⊢[PRAAx] smallEntries X b s H one) :
    Γ ⊢[PRAAx] smallEntries (matMul E X r b s) r s (b*(J*H)) T := by
  unfold smallEntries smallRow
  ipra_enter [hi,hj] with [hT,he,hx] using [subst_smallEntries,subst_matMul,subst_cell,subst_embed,subst_bounded]
  exact smallEntries_mul_at hT he hx hi hj

#print axioms smallEntries_height
#print axioms smallEntries_mul_at
#print axioms smallEntries_mul

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
