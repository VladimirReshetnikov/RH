import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassKroneckerGram

/-! Multiplication of square Kronecker tables on the ordinary lattice. Group the middle index into the consecutive blocks of the second factor. -/

set_option autoImplicit false
set_option maxHeartbeats 222000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul)
open GaussianRationalFiberVandermonde (delta)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j k r : PTm n}

open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalHorner (subst_qmul)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborRepeatedColumns (offset_lt)
open SpreadNeighborKronecker (kron subst_kron read_pair outer inner)
open SpreadMatrixTrace (same subst_same read)

variable {a b t : PTm n}

theorem products (u v w z : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul u v) (qmul w z) ≐ qmul (qmul u w) (qmul v z) :=
  (qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) (commute_nested _ _ _)).eqTrans
    (qmul_associative _ _ _).eqSymm)

theorem column_pair (A B : PTm n) (hk : Γ ⊢[PRAAx] lt k a) (ht : Γ ⊢[PRAAx] lt t b)
    (hi : Γ ⊢[PRAAx] lt i (b*a)) :
    Γ ⊢[PRAAx] cell (kron A B a b a b) i (b*k+t) ≐
      qmul (cell A (quo i b) k) (cell B (rem i b) t) := by
  have h := Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht)
  have e := div_mod_unique_at (q := k) h (.eqRefl _) ht
  refine (SpreadNeighborKronecker.read A B hi (offset_lt ht hk)).eqTrans ?_
  unfold SpreadNeighborKronecker.product
  ipra_rw [e.andE₁,e.andE₂] using [subst_qmul,subst_cell]

theorem tensor_term (A B C D : PTm n) (hk : Γ ⊢[PRAAx] lt k a) (ht : Γ ⊢[PRAAx] lt t b)
    (hi : Γ ⊢[PRAAx] lt i (b*a)) (hj : Γ ⊢[PRAAx] lt j (b*a)) :
    Γ ⊢[PRAAx] inst2 scalarBody (b*k+t) (scalarData (kron A B a b a b) (kron C D a b a b) i j) ≐
      qmul (inst2 scalarBody k (scalarData A C (quo i b) (quo j b)))
        (inst2 scalarBody t (scalarData B D (rem i b) (rem j b))) :=
  (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (column_pair _ _ hk ht hi) (read_pair _ _ hk ht hj)).eqTrans
    ((products _ _ _ _).eqTrans (qmul_congr (scalar_body_at _ _ _ _ _).eqSymm
      (scalar_body_at _ _ _ _ _).eqSymm)))

theorem tensor_row (A B C D : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hk : Γ ⊢[PRAAx] lt k a) (hi : Γ ⊢[PRAAx] lt i (b*a)) (hj : Γ ⊢[PRAAx] lt j (b*a)) :
    Γ ⊢[PRAAx] inst2 (blockBody scalarBody) k
      (pairT b (scalarData (kron A B a b a b) (kron C D a b a b) i j)) ≐
      qmul (inst2 scalarBody k (scalarData A C (quo i b) (quo j b)))
        (cell (rightMap B D b b b) (rem i b) (rem j b)) := by
  refine (block_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (qmul_congr (.eqRefl _)
    (right_map_cell _ _ _ _ _ _ _ (inner i hb) (inner j hb)).eqSymm))
  refine Prf.eqTrans ?_ (sum_multiply scalarBody _ _ _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [hk,hi,hj] using [subst_kron,subst_scalarData]
  exact (offset_at _ _ _ _).eqTrans
    ((tensor_term _ _ _ _ hk ht hi hj).eqTrans (multiply_body_at _ _ _ _).eqSymm)

theorem tensor_product (A B C D : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] lt i (b*a)) (hj : Γ ⊢[PRAAx] lt j (b*a)) :
    Γ ⊢[PRAAx] cell (rightMap (kron A B a b a b) (kron C D a b a b) (b*a) (b*a) (b*a)) i j ≐
      qmul (cell (rightMap A C a a a) (quo i b) (quo j b))
        (cell (rightMap B D b b b) (rem i b) (rem j b)) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((sum_blocks scalarBody _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (qmul_commutative _ _)
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _)
    (right_map_cell _ _ _ _ _ _ _ (outer hb hi) (outer hb hj)).eqSymm)
  refine Prf.eqTrans ?_ (sum_multiply scalarBody _ _ _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [hb,hi,hj] using [subst_cell,subst_kron,subst_rightMap,subst_scalarData]
  exact (tensor_row _ _ _ _ hb hk hi hj).eqTrans
    ((qmul_commutative _ _).eqTrans (multiply_body_at _ _ _ _).eqSymm)

#print axioms tensor_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
