import IPRADerivations.Analysis.LinearAlgebra.Matrices.IntegerHankelRecovery
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalCertifiedRowRank

/-! The same computed dual basis works for every source value.
Symmetry of the Hankel matrix turns the computed right inverse into
a left inverse without any additional rank check. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.Analysis.IntegerHankelDual

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalCertifiedRowRank (transpose_scalar_dot)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDiagonalDeterminant (diagonal)
open GaussianVandermondeCompletionElimination (delta_symm)
open RationalGaussianEmbedding (embed embed_congr embed_canonical)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalColumnComposition (first at_first)
open RationalCompanionMatrix (unit unit_column)
open RationalSquareComposition (lift mul same sameRow get compose refl assoc)
open RationalFirstColumnSolver (solved vector at_vector)
open RationalFullRankSolver (solve)
open IntegerHankel (hankel trace)
open IntegerHankelRecovery (matrix at_matrix nonsingular moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dual (T m : PTm n) := transpose (lift (solve (hankel T m) (unit m) m) m) m m

ipra_subst dual

theorem symmetric (T m : PTm n) :
    Γ ⊢[PRAAx] same (matrix T m) (transpose (matrix T m) m m) m := by
  unfold same sameRow
  ipra_enter [hi,hj]
  ipra_scope [i,j] sh Δ shifting [T,m]
  have e : Δ ⊢[PRAAx] trace T' (i+j) ≐ trace T' (j+i) := by
    ipra_congr (trace (var 0) (var 1) : PTm 2) with [.eqRefl T',add_comm i j]
  exact (at_matrix T' m' i j hi hj).eqTrans ((embed_congr e).eqTrans
    ((at_matrix T' m' j i hj hi).eqSymm.eqTrans (transpose_lookup _ _ _ _ _ hi hj).eqSymm))

theorem inverse_at (T m i j : PTm n) (h : Γ ⊢[PRAAx] nonsingular T m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (dual T m) (matrix T m) m) i j ≐ cell (diagonal qone m m) i j := by
  let S := lift (solve (hankel T m) (unit m) m) m
  have trans := transpose_scalar_dot (matrix T m) S m m i j hi hj
  refine (get (compose (refl (dual T m) m) (symmetric T m)) hi hj).eqTrans ?_
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (trans.eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hj hi).eqSymm.eqTrans ?_))
  refine (get (solved (hankel T m) (unit m) m h) hj hi).eqTrans
    ((RationalColumnComposition.get (unit_column m i hi) hj).eqTrans ?_)
  exact (RationalScalarComposition.entry _ _ _ _ hj hi).eqTrans
    ((qmul_congr (delta_symm _ _) (.eqRefl _)).eqTrans (RationalScalarComposition.entry _ _ _ _ hi hj).eqSymm)

theorem inverse (T m : PTm n) (h : Γ ⊢[PRAAx] nonsingular T m) :
    Γ ⊢[PRAAx] same (mul (dual T m) (matrix T m) m) (diagonal qone m m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [h]
  exact inverse_at _ _ _ _ h hi hj

theorem recover_at (T P m i : PTm n) (h : Γ ⊢[PRAAx] nonsingular T m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (mul (dual T m) (moments T P m) m) (slot m i) zero ≐ embed (entry P i) := by
  have hx := slot_range m i hi
  have hm := le_trans (Common.one_le_succ _) hi
  let Y := lift (vector P m) m
  have read : Γ ⊢[PRAAx] cell Y (slot m i) zero ≐ embed (entry P i) := by
    refine (matrix_lookup _ _ _ _ _ hx hm).eqTrans (embed_congr ((at_vector P m _ hx).eqTrans ?_))
    exact Foundations.SequenceComposition.entry_congr (.eqRefl P) (slot_complement m i hi)
  refine (get (assoc (dual T m) (matrix T m) Y m) hx hm).eqSymm.eqTrans
    ((get (compose (inverse T m h) (refl Y m)) hx hm).eqTrans ?_)
  exact (RationalScalarComposition.left _ _ _ _ _ hx hm).eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_one_right _ (canonical_congr read (embed_canonical _))).eqTrans read))

theorem unique (T P Q m i : PTm n) (h : Γ ⊢[PRAAx] nonsingular T m)
    (e : Γ ⊢[PRAAx] first (moments T P m) (moments T Q m) m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (entry P i) ≐ embed (entry Q i) :=
  (recover_at T P m i h hi).eqSymm.eqTrans
    ((at_first (RationalColumnComposition.compose (dual T m) e) (slot_range m i hi)).eqTrans
      (recover_at T Q m i h hi))

#print axioms inverse
#print axioms unique

end LeanProofs.IPRA.Analysis.IntegerHankelDual
