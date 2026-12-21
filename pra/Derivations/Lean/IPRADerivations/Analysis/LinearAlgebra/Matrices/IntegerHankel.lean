import IPRADerivations.Analysis.RationalArithmetic.RationalAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Core.OrderCertificates

/-! # Hankel matrices from signed integer moments

Given a sequence of signed integer pairs, read the corresponding rational
moment on each antidiagonal. For a recurrence of order `m` the coefficient
matrix and the negated next column depend only on the first `2m` moments.
A target column stores signed moments with a common denominator.
Agreement here concerns the integer codes after conversion to rationals.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.IntegerHankel

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.Table (cell table)
open RationalArithmetic (negative)
open RationalIntegerNormalization (integerCode normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signed (V i : PTm n) : ZT n := ⟨fstT (entry V i), sndT (entry V i)⟩
def trace (T i : PTm n) := integerCode (signed T i)

def hankelBody : PTm 3 := trace (var 2) (var 0 + var 1)
def hankel (T m : PTm n) := table hankelBody m m T

def tailBody : PTm 3 := negative (trace (fstT (var 2)) (var 0 + sndT (var 2)))
def tail (T m : PTm n) := table tailBody m one (pairT T m)

def targetBody : PTm 3 := normalize (signed (fstT (var 2)) (var 0)) (sndT (var 2))
def target (V D m : PTm n) := table targetBody m one (pairT V D)

ipra_subst trace [signed,ZT.subst]
ipra_subst hankel
ipra_subst tail
ipra_subst target

theorem at_hankel (T m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (hankel T m) i j ≐ trace T (i+j) := by
  ipra_table hi hj [hankelBody]

theorem at_tail (T m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (tail T m) i j ≐ negative (trace T (i+m)) := by
  ipra_table hi hj [tailBody]

theorem at_target (V D m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (target V D m) i j ≐ normalize (signed V i) D := by
  ipra_table hi hj [targetBody, signed]

def extendsTrace (T U m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m + Syn.shift m) ⟶
    trace (Syn.shift T) (var 0) ≐ trace (Syn.shift U) (var 0))
ipra_subst extendsTrace [subst_trace,Syn.subst_shift,Syn.shift_subst]

theorem extend_at {T U m i : PTm n} (h : Γ ⊢[PRAAx] extendsTrace T U m)
    (hi : Γ ⊢[PRAAx] lt i (m+m)) : Γ ⊢[PRAAx] trace T i ≐ trace U i := by
  ipra_elim h at i with [hi] using [extendsTrace,subst_trace]

theorem same_hankel (T U m : PTm n) (h : Γ ⊢[PRAAx] extendsTrace T U m) :
    Γ ⊢[PRAAx] hankel T m ≐ hankel U m := by
  ipra_table_ext [hi,hj] with [h] using [subst_extendsTrace]
  exact (at_hankel _ _ _ _ hi hj).eqTrans
    ((extend_at h (by ipra_le sl hi + sl (le_of_lt hj))).eqTrans (at_hankel _ _ _ _ hi hj).eqSymm)

theorem same_tail (T U m : PTm n) (h : Γ ⊢[PRAAx] extendsTrace T U m) :
    Γ ⊢[PRAAx] tail T m ≐ tail U m := by
  ipra_table_ext [hi,hj] with [h] using [subst_extendsTrace]
  exact (at_tail _ _ _ _ hi hj).eqTrans
    ((RationalAlgebra.negative_congr (extend_at h (by ipra_le sl hi))).eqTrans (at_tail _ _ _ _ hi hj).eqSymm)

#print axioms at_hankel
#print axioms at_tail
#print axioms at_target
#print axioms same_hankel
#print axioms same_tail

end LeanProofs.IPRA.Analysis.IntegerHankel
