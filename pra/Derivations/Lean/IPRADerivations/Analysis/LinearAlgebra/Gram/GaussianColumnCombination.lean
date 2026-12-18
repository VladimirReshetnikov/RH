import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnTransfer
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianWeightedWeyl

/-! # Squared lengths of a matrix of linear combinations

The coefficient bound is on the sum of the complex sizes in each
column. The estimate has no additional factor from either dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.GaussianColumnTransfer

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (sign subst_sign)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalL1 (square_monotone)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open RationalAlgebra (multiply_monotone_right)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE transitive)
open RationalArithmetic (multiply subst_multiply)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue)
open TerminalRowGramHadamardSchedule (columnCaps subst_columnCaps)
open TerminalWeightedRow (mass subst_mass row_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C b k l j W R : PTm n}

def sliceBody : PTm 3 := cell (fstT (var 2)) (var 0) (sndT (var 2))
def slice (C k j : PTm n) := table sliceBody k one (pairT C j)
def sizes (C k l W : PTm n) := Fm.all (lt (var 0) (Syn.shift l) ⟶
  rationalLE (mass (slice (Syn.shift C) (Syn.shift k) (var 0)) (Syn.shift k)) (Syn.shift W))

ipra_subst slice
ipra_subst sizes [Syn.subst_shift,Syn.shift_subst,subst_slice,subst_mass,subst_rationalLE]

theorem slice_agrees (C k j : PTm n) : Γ ⊢[PRAAx] agrees C (slice C k j) k j zero := by
  unfold agrees
  ipra_enter [hi] using [subst_slice]
  refine Prf.eqSymm ((table_lookup sliceBody _ one _ _ zero hi (le_refl one)).eqTrans ?_)
  ipra_eval [sliceBody]

theorem combination (hj : Γ ⊢[PRAAx] lt j l)
    (v : Γ ⊢[PRAAx] columnCaps one A b k zero R)
    (h : Γ ⊢[PRAAx] sizes C k l W) (pos : Γ ⊢[PRAAx] sign R) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue one (rightMap A C b k l) b zero j)
      (multiply (multiply W W) R) := by
  ipra_specialize h at j as w with [hj] using [sizes]
  have p := (row_bound (Γ := Γ) A (slice C k j) zero k).andE₁
  have e := diagonal one zero (mapped (b := b) A (slice_agrees C k j) hj (le_refl one))
  exact rationalLE_congr e.eqSymm (.eqRefl _) (transitive
    (GaussianWeightedWeyl.actual A _ b k R v)
    (multiply_monotone_right _ _ R pos (square_monotone _ _ p w)))

theorem combinations (v : Γ ⊢[PRAAx] columnCaps one A b k zero R)
    (h : Γ ⊢[PRAAx] sizes C k l W) (pos : Γ ⊢[PRAAx] sign R) :
    Γ ⊢[PRAAx] columnCaps one (rightMap A C b k l) b l zero (multiply (multiply W W) R) := by
  unfold columnCaps
  ipra_enter [hj] with [v,h,pos] using [subst_rightMap,subst_sizes,subst_columnCaps,subst_sign,
    subst_multiply,subst_diagonalValue,subst_rationalLE]
  exact combination hj v h pos

#print axioms slice_agrees
#print axioms combination
#print axioms combinations

end LeanProofs.IPRA.Analysis.GaussianColumnTransfer
