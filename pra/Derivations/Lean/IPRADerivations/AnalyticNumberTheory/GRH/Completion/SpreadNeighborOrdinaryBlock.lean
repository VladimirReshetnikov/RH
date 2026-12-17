import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianSmallTables
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCancellation
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.LogicTactics

/-! The one-summand trace block of the ordinary discriminant.
For the order ω² − ω + 2310 = 0 of discriminant −9239 the trace
form of the rank one Hermitian lattice in the basis 1, ω is the
integer table with rows (2, 1) and (1, 4620). It is the Gram table
of an explicit frame with three rows and Gaussian integer entries:
the columns are (1, i, 0) and (1 + 9i, 9, 64 + 19i). Both tables are
generated closed codes, and the identity is checked entry by entry.
A table equality on a two by two square is reduced to its four
entries. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrdinaryBlock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open SpreadOrthogonalProjector (gram)
open SpreadMatrixTrace (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

alias lt_two_cases := LeanProofs.IPRA.Foundations.BackwardViability.bit_of_lt_two
alias same_of_cells := GaussianSmallTables.same_of_cells
alias gram_cell3 := GaussianSmallTables.gram_cell3
alias gram_value := GaussianSmallTables.gram_value

private theorem l02 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
private theorem l12 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
private theorem l03 : Γ ⊢[PRAAx] lt (zero : PTm n) (succ two) := by ipra_le!
private theorem l13 : Γ ⊢[PRAAx] lt (one : PTm n) (succ two) := by ipra_le!
private theorem l23 : Γ ⊢[PRAAx] lt (two : PTm n) (succ two) := by ipra_le!

/-! ### The tables -/

/-- The Gaussian integer `a + b i`. -/
abbrev gi (a b : PTm n) := GaussianSmallTables.gi a b

def reEntry (r j : PTm n) : PTm n :=
  monus one r + j*(num 9*(r*monus two r) + num 64*monus r one)

def imEntry (r j : PTm n) : PTm n :=
  j*(num 9*monus one r + num 19*monus r one) + (r*monus two r)*monus one j

def blockValue (i j : PTm n) : PTm n := one + monus one i*monus one j + num 4619*(i*j)

alias subst_gi := GaussianSmallTables.subst_gi

ipra_subst reEntry
ipra_subst imEntry
ipra_subst blockValue

def primalBody : PTm 3 := gi (reEntry (var 0) (var 1)) (imEntry (var 0) (var 1))

def blockBody : PTm 3 := naturalPoint (blockValue (var 0) (var 1))

/-- The frame: three rows, two columns. -/
def primal : PTm n := table primalBody (succ two) two zero

/-- The trace block: rows (2, 1) and (1, 4620). -/
def block : PTm n := table blockBody two two zero

ipra_subst primal [subst_table]
ipra_subst block [subst_table]

alias gi_congr := GaussianSmallTables.gi_congr

theorem primal_at (r j : PTm n) (hr : Γ ⊢[PRAAx] lt r (succ two)) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell primal r j ≐ gi (reEntry r j) (imEntry r j) := by
  refine (table_lookup _ _ _ _ _ _ hr hj).eqTrans ?_
  ipra_eval [inst3,primalBody,gi,subst_gi,subst_reEntry,subst_imEntry]

theorem block_at (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell block i j ≐ naturalPoint (blockValue i j) := by
  refine (table_lookup _ _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [inst3,blockBody,subst_naturalPoint,subst_blockValue]

/-! ### Entries -/

private theorem m10 : Γ ⊢[PRAAx] monus one (zero : PTm n) ≐ one := monus_zero one
private theorem m11 : Γ ⊢[PRAAx] monus one (one : PTm n) ≐ zero := monus_self one
private theorem m12 : Γ ⊢[PRAAx] monus one (two : PTm n) ≐ zero :=
  (succ_monus_succ zero one).eqTrans (zero_monus one)
private theorem m20 : Γ ⊢[PRAAx] monus two (zero : PTm n) ≐ two := monus_zero two
private theorem m21 : Γ ⊢[PRAAx] monus two (one : PTm n) ≐ one :=
  (succ_monus_succ one zero).eqTrans (monus_zero one)
private theorem m22 : Γ ⊢[PRAAx] monus two (two : PTm n) ≐ zero := monus_self two
private theorem m01 : Γ ⊢[PRAAx] monus zero (one : PTm n) ≐ zero := zero_monus one

private theorem re00 : Γ ⊢[PRAAx] reEntry (zero : PTm n) zero ≐ one := by
  unfold reEntry
  ipra_rw [m10,m20,m01]
  ipra_ring
private theorem im00 : Γ ⊢[PRAAx] imEntry (zero : PTm n) zero ≐ zero := by
  unfold imEntry
  ipra_rw [m10,m20,m01]
  ipra_ring
private theorem re10 : Γ ⊢[PRAAx] reEntry (one : PTm n) zero ≐ zero := by
  unfold reEntry
  ipra_rw [m11,m21]
  ipra_ring
private theorem im10 : Γ ⊢[PRAAx] imEntry (one : PTm n) zero ≐ one := by
  unfold imEntry
  ipra_rw [m11,m21,m10]
  ipra_ring
private theorem re20 : Γ ⊢[PRAAx] reEntry (two : PTm n) zero ≐ zero := by
  unfold reEntry
  ipra_rw [m12,m22,m21]
  ipra_ring
private theorem im20 : Γ ⊢[PRAAx] imEntry (two : PTm n) zero ≐ zero := by
  unfold imEntry
  ipra_rw [m12,m22,m21,m10]
  ipra_ring
private theorem re01 : Γ ⊢[PRAAx] reEntry (zero : PTm n) one ≐ one := by
  unfold reEntry
  ipra_rw [m10,m20,m01]
  ipra_ring
private theorem im01 : Γ ⊢[PRAAx] imEntry (zero : PTm n) one ≐ num 9 := by
  unfold imEntry
  ipra_rw [m10,m20,m01,m11]
  ipra_ring
private theorem re11 : Γ ⊢[PRAAx] reEntry (one : PTm n) one ≐ num 9 := by
  unfold reEntry
  ipra_rw [m11,m21]
  ipra_ring
private theorem im11 : Γ ⊢[PRAAx] imEntry (one : PTm n) one ≐ zero := by
  unfold imEntry
  ipra_rw [m11,m21]
  ipra_ring
private theorem re21 : Γ ⊢[PRAAx] reEntry (two : PTm n) one ≐ num 64 := by
  unfold reEntry
  ipra_rw [m12,m22,m21]
  ipra_ring
private theorem im21 : Γ ⊢[PRAAx] imEntry (two : PTm n) one ≐ num 19 := by
  unfold imEntry
  ipra_rw [m12,m22,m21,m11]
  ipra_ring

theorem primal00 : Γ ⊢[PRAAx] cell (primal : PTm n) zero zero ≐ gi one zero :=
  (primal_at _ _ l03 l02).eqTrans (gi_congr re00 im00)
theorem primal10 : Γ ⊢[PRAAx] cell (primal : PTm n) one zero ≐ gi zero one :=
  (primal_at _ _ l13 l02).eqTrans (gi_congr re10 im10)
theorem primal20 : Γ ⊢[PRAAx] cell (primal : PTm n) two zero ≐ gi zero zero :=
  (primal_at _ _ l23 l02).eqTrans (gi_congr re20 im20)
theorem primal01 : Γ ⊢[PRAAx] cell (primal : PTm n) zero one ≐ gi one (num 9) :=
  (primal_at _ _ l03 l12).eqTrans (gi_congr re01 im01)
theorem primal11 : Γ ⊢[PRAAx] cell (primal : PTm n) one one ≐ gi (num 9) zero :=
  (primal_at _ _ l13 l12).eqTrans (gi_congr re11 im11)
theorem primal21 : Γ ⊢[PRAAx] cell (primal : PTm n) two one ≐ gi (num 64) (num 19) :=
  (primal_at _ _ l23 l12).eqTrans (gi_congr re21 im21)

open GaussianSmallTables (natural_congr)

private theorem value00 : Γ ⊢[PRAAx] blockValue (zero : PTm n) zero ≐ two := by
  unfold blockValue
  ipra_rw [m10]
  ipra_ring
private theorem value01 : Γ ⊢[PRAAx] blockValue (zero : PTm n) one ≐ one := by
  unfold blockValue
  ipra_rw [m10,m11]
  ipra_ring
private theorem value10 : Γ ⊢[PRAAx] blockValue (one : PTm n) zero ≐ one := by
  unfold blockValue
  ipra_rw [m11,m10]
  ipra_ring
private theorem value11 : Γ ⊢[PRAAx] blockValue (one : PTm n) one ≐ num 4620 := by
  unfold blockValue
  ipra_rw [m11]
  ipra_ring

theorem block00 : Γ ⊢[PRAAx] cell (block : PTm n) zero zero ≐ naturalPoint two :=
  (block_at _ _ l02 l02).eqTrans (natural_congr value00)
theorem block01 : Γ ⊢[PRAAx] cell (block : PTm n) zero one ≐ naturalPoint one :=
  (block_at _ _ l02 l12).eqTrans (natural_congr value01)
theorem block10 : Γ ⊢[PRAAx] cell (block : PTm n) one zero ≐ naturalPoint one :=
  (block_at _ _ l12 l02).eqTrans (natural_congr value10)
theorem block11 : Γ ⊢[PRAAx] cell (block : PTm n) one one ≐ naturalPoint (num 4620) :=
  (block_at _ _ l12 l12).eqTrans (natural_congr value11)

/-! ### The Gram identity -/

theorem gram00 : Γ ⊢[PRAAx] cell (gram (primal : PTm n) (succ two) two) zero zero ≐
    naturalPoint two :=
  gram_value l02 l02 primal00 primal10 primal20 primal00 primal10 primal20
    (by unfold gi GaussianSmallTables.gi naturalPoint; ipra_gauss_eq)

theorem gram01 : Γ ⊢[PRAAx] cell (gram (primal : PTm n) (succ two) two) zero one ≐
    naturalPoint one :=
  gram_value l02 l12 primal00 primal10 primal20 primal01 primal11 primal21
    (by unfold gi GaussianSmallTables.gi naturalPoint; ipra_gauss_eq)

theorem gram10 : Γ ⊢[PRAAx] cell (gram (primal : PTm n) (succ two) two) one zero ≐
    naturalPoint one :=
  gram_value l12 l02 primal01 primal11 primal21 primal00 primal10 primal20
    (by unfold gi GaussianSmallTables.gi naturalPoint; ipra_gauss_eq)

theorem gram11 : Γ ⊢[PRAAx] cell (gram (primal : PTm n) (succ two) two) one one ≐
    naturalPoint (num 4620) :=
  gram_value l12 l12 primal01 primal11 primal21 primal01 primal11 primal21
    (by unfold gi GaussianSmallTables.gi naturalPoint; ipra_gauss_eq)

/-- **The trace block of the ordinary discriminant is the Gram table of the frame.** -/
theorem block_gram :
    Γ ⊢[PRAAx] same (block : PTm n) (gram primal (succ two) two) two two :=
  same_of_cells (block00.eqTrans gram00.eqSymm) (block01.eqTrans gram01.eqSymm)
    (block10.eqTrans gram10.eqSymm) (block11.eqTrans gram11.eqSymm)

#print axioms same_of_cells
#print axioms block_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrdinaryBlock
