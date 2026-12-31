import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarDiagonalDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareComposition
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNumeratorReading
import IPRADerivations.Foundations.SignedRowCongruence

/-! # Applying an integral Gaussian matrix to a signed column

Read a matrix of ordinary integers stored as Gaussian rationals.
The signed dot program computes the same column as matrix multiplication.
In particular AB = P I gives A(Bx) = P x for every signed column x. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianSignedAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.Table (table table_lookup cell subst_cell)
open SourceCoefficientReductionIntegerReading (integerPos integerNeg subst_integerPos subst_integerNeg)
open SpreadNeighborIntegral (integer subst_integer)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalar_body_at subst_scalarData)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_dot weight_upper)
open GaussianSignedScalar (signed signed_congr signed_balance signed_mul subst_signed)
open GaussianTranslatedNonconstant (recode)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSignedInteger (natCode normalize_one)
open RationalSquareComposition (same mul)
open LeanProofs.IPRA.ZB (action actionArgs action_at dot dotBody dot_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def code (z : ZT n) := signed z.pos z.neg
def read (q : PTm n) : ZT n := ⟨integerPos q,integerNeg q⟩

def row : ZB := ZB.bundle (k := 1) (read (cell (var 2) (var 1) (var 0)))

theorem subst_code {m : ℕ} (σ : Fin n → PTm m) (z : ZT n) :
    Syn.subst σ (code z) = code (z.subst σ) := subst_signed σ z.pos z.neg

ipra_subst read [ZT.subst,subst_integerPos,subst_integerNeg]

theorem row_at (A i j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (row.val j (pairT i A)) (read (cell A i j)) := by
  have e := ZB.bundle_at (Γ := Γ) (k := 1)
    (read (cell (var 2) (var 1) (var 0))) j ![i,A]
  rw [subst_read,subst_cell] at e
  exact e

def integers (A m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      integer (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))))

def reads (B j m : PTm n) (f : ZB) (y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift B) (var 0) (Syn.shift j) ≐ code (f.val (var 0) (Syn.shift y)))

ipra_subst integers [Syn.shift_subst,Syn.subst_shift,subst_integer,subst_cell]
ipra_subst reads [Syn.shift_subst,Syn.subst_shift,subst_cell,subst_code,ZB.subst_val]

theorem integer_at {A i j m : PTm n} (ha : Γ ⊢[PRAAx] integers A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integer (cell A i j) := by
  unfold integers at ha
  ipra_elim ha at i with [hi] using [Syn.subst_up_shift,subst_integer,subst_cell]
    at j with [hj] using [subst_cell,subst_integer]

theorem encode_mul {x y : PTm n} {a b : ZT n}
    (hx : Γ ⊢[PRAAx] recode x ≐ code a) (hy : Γ ⊢[PRAAx] y ≐ code b) :
    Γ ⊢[PRAAx] qmul x y ≐ code (a*b) :=
  (qmul_recode_left x y).eqSymm.eqTrans ((qmul_congr hx hy).eqTrans (signed_mul _ _ _ _))

theorem dot_read (A B m i j : PTm n) (f : ZB) (y : PTm n)
    (ha : Γ ⊢[PRAAx] integers A m) (hi : Γ ⊢[PRAAx] lt i m)
    (hc : Γ ⊢[PRAAx] reads B j m f y) :
    Γ ⊢[PRAAx] scalarDot A B m i j ≐ code (dot row f m (pairT i A) y) := by
  refine GaussianSignedScalar.signed_sum scalarBody (dotBody row f).pos (dotBody row f).neg
    m _ (pairT (pairT i A) y) ?_
  ipra_enter [hk] with [hi,ha] using [subst_integers,subst_scalarData,subst_pairT]
  ipra_scope k sh Δ
  have e : Δ ⊢[PRAAx] recode (cell (sh A) (sh i) k) ≐ code (row.val k (pairT (sh i) (sh A))) :=
    Prf.eqTrans (integer_at ha hi hk) (signed_congr (ZT.eq_symm (row_at (sh A) (sh i) k)))
  exact (scalar_body_at _ _ _ _ _).eqTrans ((encode_mul e hc.allImpOpen).eqTrans
    (signed_congr (ZT.eq_symm (dot_at row f _ _ _))))

theorem product_read (A B m j : PTm n) (f : ZB) (y : PTm n)
    (ha : Γ ⊢[PRAAx] integers A m) (hj : Γ ⊢[PRAAx] lt j m)
    (hc : Γ ⊢[PRAAx] reads B j m f y) :
    Γ ⊢[PRAAx] reads (mul A B m) j m (action row f) (actionArgs m A y) := by
  unfold reads
  ipra_enter [hi] with [ha,hj,hc] using [RationalSquareComposition.subst_mul,
    subst_integers,subst_reads,ZB.subst_actionArgs]
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((dot_read _ _ _ _ _ _ _ ha hi hc).eqTrans
      (signed_congr (ZT.eq_symm (action_at row f _ _ _ _))))

private def columnBody (f : ZB) : PTm 3 := code (f.val (var 0) (var 2))
private def column (f : ZB) (m y : PTm n) := table (columnBody f) m m y

private theorem column_at (f : ZB) (m y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (column f m y) i j ≐ code (f.val i y) := by
  have e := table_lookup (columnBody f) m m y i j hi hj
  unfold columnBody at e
  rw [subst_code,ZB.subst_val] at e
  exact e

private theorem reads_column (f : ZB) (m y j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] reads (column f m y) j m f y := by
  unfold reads
  ipra_enter [hi] with [hj] using [column,Foundations.Table.subst_table]
  exact column_at f _ _ _ _ hi hj

theorem compose_at (f : ZB) (A B m P y i : PTm n)
    (ha : Γ ⊢[PRAAx] integers A m) (hb : Γ ⊢[PRAAx] integers B m)
    (he : Γ ⊢[PRAAx] same (mul A B m) (diagonal (embed (natCode P)) m m) m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] ZT.eq (dot row (action row f) m (pairT i A) (actionArgs m B y))
      (ZT.ofNat P * f.val i y) := by
  let E := column f m y
  let D := diagonal (embed (natCode P)) m m
  have h := product_read B E m i f y hb hi (reads_column f m y i hi)
  have e := RationalSquareComposition.trans (RationalSquareComposition.symm
    (RationalSquareComposition.assoc A B E m))
    (RationalSquareComposition.compose he (RationalSquareComposition.refl E m))
  have u : Γ ⊢[PRAAx] cell (mul A (mul B E m) m) i i ≐
      code (dot row (action row f) m (pairT i A) (actionArgs m B y)) :=
    (right_map_cell _ _ _ _ _ _ _ hi hi).eqTrans (dot_read _ _ _ _ _ _ _ ha hi h)
  have c : Γ ⊢[PRAAx] cell (mul D E m) i i ≐ code (ZT.ofNat P * f.val i y) :=
    (right_map_cell D E m m m i i hi hi).eqTrans
      ((diagonal_dot _ _ _ _ _ _ hi).eqTrans
        ((qmul_congr ((weight_upper _ _ _ hi).eqTrans (embed_congr (normalize_one (ZT.ofNat P))))
          (column_at f m y i i hi hi)).eqTrans (signed_mul _ _ _ _)))
  exact signed_balance (u.eqSymm.eqTrans ((RationalSquareComposition.get e hi hi).eqTrans c))

#print axioms row_at
#print axioms integer_at
#print axioms encode_mul
#print axioms dot_read
#print axioms product_read
#print axioms compose_at

end LeanProofs.IPRA.Analysis.GaussianSignedAction
