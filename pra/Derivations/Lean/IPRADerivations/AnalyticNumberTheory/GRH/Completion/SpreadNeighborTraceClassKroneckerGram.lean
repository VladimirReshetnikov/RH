import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassKroneckerTerms

/-! An integral form with a rational Gram presentation
remains so under Kronecker products. The rectangular row
counts and the rank of each factor remain unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open SpreadNeighborRepeatedColumns (offset_lt)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)
variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open GaussianRationalBlockSums (sum_blocks)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalPowerAlgebra (qmul_commutative)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)

theorem gram_at (A B a b : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i (p*m)) (hj : Γ ⊢[PRAAx] lt j (p*m)) :
    Γ ⊢[PRAAx] cell (gram (kron A B a b m p) (b*a) (p*m)) i j ≐
      qmul (cell (gram A a m) (quo i p) (quo j p)) (cell (gram B b p) (rem i p) (rem j p)) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((sum_blocks scalarBody _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (qmul_commutative _ _)
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _)
    (right_map_cell _ _ _ _ _ _ _ (outer hp hi) (outer hp hj)).eqSymm)
  refine Prf.eqTrans ?_ (sum_multiply scalarBody _ _ _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [hp,hi,hj] using [subst_cell,subst_kron,subst_gram,subst_scalarData,subst_adjoint]
  exact (grouped _ _ _ hp hk hi hj).eqTrans
    ((qmul_commutative _ _).eqTrans (multiply_body_at _ _ _ _).eqSymm)

theorem factor {A B C D : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (u : Γ ⊢[PRAAx] same C (gram A a m) m m) (v : Γ ⊢[PRAAx] same D (gram B b p) p p) :
    Γ ⊢[PRAAx] same (kron C D m p m p) (gram (kron A B a b m p) (b*a) (p*m)) (p*m) (p*m) := by
  ipra_enter [hi,hj] with [u,v,hp] using [subst_cell,subst_kron,subst_gram,subst_same]
  exact (read _ _ hi hj).eqTrans ((qmul_congr (SpreadMatrixTrace.read u (outer hp hi) (outer hp hj))
    (SpreadMatrixTrace.read v (inner _ hp) (inner _ hp))).eqTrans (gram_at _ _ _ _ hp hi hj).eqSymm)

theorem integers {C D : PTm n} (hp : Γ ⊢[PRAAx] le one p) (u : Γ ⊢[PRAAx] integral C m)
    (v : Γ ⊢[PRAAx] integral D p) : Γ ⊢[PRAAx] integral (kron C D m p m p) (p*m) := by
  ipra_enter [hi,hj] with [hp,u,v] using [subst_integer,subst_cell,subst_kron,subst_integral]
  ipra_rw [read _ _ hi hj] using [subst_integer]
  unfold product
  exact SpreadNeighborIntegralProduct.multiply (SpreadNeighborResidueMatrix.entry u (outer hp hi) (outer hp hj))
    (SpreadNeighborResidueMatrix.entry v (inner _ hp) (inner _ hp))

#print axioms factor
#print axioms integers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker
