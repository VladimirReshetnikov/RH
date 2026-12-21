import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnComposition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRankSolver
import IPRADerivations.Foundations.SequenceLookupTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # Reading and solving for a reversed first column

The entries of a coefficient list run from highest to lowest degree.
A matrix acting on powers in ascending order uses the opposite order.
Reversing twice recovers all entries of the first column, even when
no canonical shape is assumed for the input matrix.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis.RationalFirstColumnSolver

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.Table (cell table subst_cell)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement subst_slot)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRightMapCode (right_map_square)
open GaussianScalarColumnSelection (cell_congr)
open RationalColumnComposition (first equal)
open RationalFullRankSolver (solve full equation)
open RationalGaussianEmbedding (embed_congr)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalSquareComposition (same sameRow lift mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 2 := cell (fstT (var 1)) (slot (sndT (var 1)) (var 0)) zero
def read (T m : PTm n) := sequence body m (pairT T m)
def vectorBody : PTm 3 := entry (fstT (var 2)) (slot (sndT (var 2)) (var 0))
def vector (P m : PTm n) := table vectorBody m one (pairT P m)
def regular (A m : PTm n) := rank (lift A m) m m ≐ m

ipra_subst read
ipra_subst vector
ipra_subst regular

theorem regular_congr {A B m : PTm n}
    (e : Γ ⊢[PRAAx] A ≐ B) (h : Γ ⊢[PRAAx] regular A m) : Γ ⊢[PRAAx] regular B m := by
  ipra_rw [← e] using [subst_regular]
  exact h

theorem read_entry (A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (read A m) i ≐ cell A (slot m i) zero := by
  ipra_seq hi [body, subst_cell, subst_slot]

theorem at_vector (P m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (vector P m) i zero ≐ entry P (slot m i) := by
  ipra_table hi (le_refl one) [vectorBody]

theorem reverse (A m : PTm n) :
    Γ ⊢[PRAAx] first (lift (vector (read A m) m) m) (lift A m) m := by
  unfold first equal
  ipra_enter [hi]
  ipra_scope i sh Δ shifting [A,m]
  have hm := le_trans (Common.one_le_succ _) hi
  refine (matrix_lookup _ _ _ _ _ hi hm).eqTrans (Prf.eqTrans (embed_congr ?_) (matrix_lookup _ _ _ _ _ hi hm).eqSymm)
  have h := slot_range m' i hi
  exact (at_vector _ _ _ hi).eqTrans ((read_entry _ _ _ h).eqTrans
    (cell_congr (.eqRefl A') (slot_complement m' i hi) (.eqRefl zero)))

/-- The solver works for every right-hand side, including a unit matrix
or the single column of a Hankel system. -/
theorem solved (A B m : PTm n) (h : Γ ⊢[PRAAx] regular A m) :
    Γ ⊢[PRAAx] same (mul (lift A m) (lift (solve A B m) m) m) (lift B m) m := by
  have t : Γ ⊢[PRAAx] full A m := GaussianRationalTransposeRank.embedded A m h
  unfold same sameRow
  ipra_enter [hi,hj] with [t] using [RationalFullRankSolver.subst_full]
  ipra_scope [i,j] _ _ shifting [A,B,m]
  exact (cell_congr (right_map_square _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    ((equation A' B' m' i j t hi hj).eqSymm.eqTrans (matrix_lookup _ _ _ _ _ hi hj).eqSymm)

#print axioms reverse
#print axioms solved

end LeanProofs.IPRA.Analysis.RationalFirstColumnSolver
