import IPRADerivations.Analysis.LinearAlgebra.Matrices.IntegerHankel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFirstColumnSolver

/-! # Recovering coefficients and recurrences from signed moments

The same Hankel matrix gives both the polynomial associated with a
column of moments and the recurrence for the original sequence.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis.IntegerHankelRecovery

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell)
open IntegerHankel (signed trace hankel target tail extendsTrace same_hankel same_tail)
open RationalArithmetic (negative)
open RationalColumnComposition (first at_first)
open RationalFirstColumnSolver (read vector regular reverse solved)
open RationalFullRankSolver (solve)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerNormalization (normalize)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalSquareComposition (lift mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nonsingular (T m : PTm n) := regular (hankel T m) m

def recover (T R m : PTm n) := read (solve (hankel T m) R m) m
def polynomial (T V D m : PTm n) := recover T (target V D m) m
def modulus (T m : PTm n) := recover T (tail T m) m

def matrix (T m : PTm n) := lift (hankel T m) m
def moments (T P m : PTm n) := mul (matrix T m) (lift (vector P m) m) m

ipra_subst nonsingular
ipra_subst recover
ipra_subst polynomial
ipra_subst modulus
ipra_subst matrix
ipra_subst moments

/-- Agreement through the first `2m` moments fixes every coefficient code,
even if the system is singular. -/
theorem same_modulus (T U m : PTm n) (h : Γ ⊢[PRAAx] extendsTrace T U m) :
    Γ ⊢[PRAAx] modulus T m ≐ modulus U m := by
  unfold modulus recover
  ipra_rw [same_hankel _ _ _ h, same_tail _ _ _ h]
    using [RationalFirstColumnSolver.subst_read, RationalFullRankSolver.subst_solve]

theorem at_matrix (T m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix T m) i j ≐ embed (trace T (i+j)) :=
  (matrix_lookup _ _ _ _ _ hi hj).eqTrans (embed_congr (IntegerHankel.at_hankel T m i j hi hj))

theorem solution (T R m : PTm n) (h : Γ ⊢[PRAAx] nonsingular T m) :
    Γ ⊢[PRAAx] first (moments T (recover T R m) m) (lift R m) m :=
  RationalColumnComposition.join
    (RationalColumnComposition.compose (matrix T m) (reverse (solve (hankel T m) R m) m))
    (RationalColumnComposition.restrict (solved (hankel T m) R m h))

theorem solution_at (T R m i : PTm n) (h : Γ ⊢[PRAAx] nonsingular T m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (moments T (recover T R m) m) i zero ≐ embed (cell R i zero) :=
  (at_first (solution T R m h) hi).eqTrans
    (matrix_lookup _ _ _ _ _ hi (le_trans (Common.one_le_succ _) hi))

theorem at_polynomial (T V D m i : PTm n) (h : Γ ⊢[PRAAx] nonsingular T m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (moments T (polynomial T V D m) m) i zero ≐ embed (normalize (signed V i) D) :=
  (solution_at T (target V D m) m i h hi).eqTrans
    (embed_congr (IntegerHankel.at_target V D m i zero hi (le_refl one)))

theorem at_modulus (T m i : PTm n) (h : Γ ⊢[PRAAx] nonsingular T m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (moments T (modulus T m) m) i zero ≐ embed (negative (trace T (i+m))) :=
  (solution_at T (tail T m) m i h hi).eqTrans
    (embed_congr (IntegerHankel.at_tail T m i zero hi (le_refl one)))

#print axioms at_modulus
#print axioms at_polynomial

end LeanProofs.IPRA.Analysis.IntegerHankelRecovery
