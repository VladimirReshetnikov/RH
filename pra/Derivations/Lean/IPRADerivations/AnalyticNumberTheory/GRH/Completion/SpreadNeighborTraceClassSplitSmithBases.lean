import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTensor

/-! Carry two forward and two backward integral basis matrices.
The only constraint on their mixed pairing is support on the
diagonal, so no unit condition on the diagonal entries is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero canonical
  canonical_congr qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalConjugation (point point_add point_sub point_mul point_congr point_zero point_one)
open SpreadCodedCyclotomicGramInverse (point_delta delta_symm_eq isIntCell_delta primeBlock
  primeInv primeInv_at primeBlock_cell_eq_sub subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

open GaussianRationalFiberVandermonde (table_scalar_shape)

def compatible (B u L R H K : PTm n) :=
  integerCells L u ⋏ integerCells R u ⋏ integerCells H u ⋏ integerCells K u ⋏
  same (rightMap H L u u u) (matId u) u u ⋏
  same (rightMap K R u u u) (matId u) u u ⋏ diagonalOnly (pairFrame B L R u) u

ipra_subst compatible [subst_integerCells,subst_same,subst_rightMap,subst_matId,subst_diagonalOnly,subst_pairFrame]

structure Bases (n : ℕ) where
  L : PTm n
  R : PTm n
  H : PTm n
  K : PTm n

def valid (B u : PTm n) (f : Bases n) := compatible B u f.L f.R f.H f.K

def blockBases (p t : PTm n) : Bases n :=
  ⟨left (pred p) t,right p t,undo (pred p) t,back (pred p) t⟩

def join (m u : PTm n) (f g : Bases n) : Bases n :=
  ⟨kron f.L g.L m m u u, kron f.R g.R m m u u,
    kron f.H g.H m m u u, kron f.K g.K m m u u⟩

theorem valid_block (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] lt t (pred p)) :
    Γ ⊢[PRAAx] valid (primeBlock p) (pred p) (blockBases p t) :=
  .andI (left_integer _ _) (.andI (right_integer _ _) (.andI (undo_integer _ _)
    (.andI (back_integer _ _) (.andI (left_inverse ht)
      (.andI (reverse_pair (table_scalar_shape _ _ _ _) (right_inverse ht)) (prime_diagonal hp ht))))))

theorem valid_join {m : PTm n} {f g : Bases n}
    (a : Γ ⊢[PRAAx] valid A m f) (b : Γ ⊢[PRAAx] valid B u g) :
    Γ ⊢[PRAAx] valid (kron A B m m u u) (m*u) (join m u f g) := by
  unfold valid compatible at a b
  ipra_rcases a as ⟨a₁,a₂,a₃,a₄,la,ra,da⟩
  ipra_rcases b as ⟨b₁,b₂,b₃,b₄,lb,rb,db⟩
  have c := kron_isKron (Γ := Γ) A B m m u u
  have l := kron_isKron (Γ := Γ) f.L g.L m m u u
  have r := kron_isKron (Γ := Γ) f.R g.R m m u u
  have h := kron_isKron (Γ := Γ) f.H g.H m m u u
  have k := kron_isKron (Γ := Γ) f.K g.K m m u u
  exact .andI (integerCells_of_isKron l a₁ b₁) (.andI (integerCells_of_isKron r a₂ b₂)
    (.andI (integerCells_of_isKron h a₃ b₃) (.andI (integerCells_of_isKron k a₄ b₄)
      (.andI (tensor_inverse h l la lb) (.andI (tensor_inverse k r ra rb)
        (tensor_diagonal (tensor_product (tensor_star l) (tensor_product c r)) da db))))))

theorem valid_congr {m : PTm n} {f : Bases n}
    (b : Γ ⊢[PRAAx] A ≐ B) (e : Γ ⊢[PRAAx] m ≐ u)
    (a : Γ ⊢[PRAAx] valid B u f) : Γ ⊢[PRAAx] valid A m f := by
  unfold valid
  ipra_rw [b,e] using [subst_compatible]
  exact a

#print axioms valid_block
#print axioms valid_join
#print axioms valid_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
