import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPullback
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
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul qadd qzero ofGaussian subst_ofGaussian)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open ComplexLogarithmRemainder (code subst_code)
open SpreadOrthogonalProjector (adjoint adjoint_at gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Small indices -/

theorem lt_two_cases {i : PTm n} (h : Γ ⊢[PRAAx] lt i two) :
    Γ ⊢[PRAAx] (i ≐ zero) ⋎ (i ≐ one) :=
  .orE (lt_succ_cases h)
    (.orE (lt_succ_cases (Prf.hyp0 : (lt i one) :: Γ ⊢[PRAAx] lt i one))
      (lt_zero_absurd _ Prf.hyp0) (.orI₁ Prf.hyp0))
    (.orI₂ Prf.hyp0)

private theorem cellc (A : PTm n) {i j a b : PTm n} (hi : Γ ⊢[PRAAx] i ≐ a)
    (hj : Γ ⊢[PRAAx] j ≐ b) : Γ ⊢[PRAAx] cell A i j ≐ cell A a b := by
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl A, hi, hj]

/-- A table equality on a two by two square follows from its four entries. -/
theorem same_of_cells {A B : PTm n}
    (h00 : Γ ⊢[PRAAx] cell A zero zero ≐ cell B zero zero)
    (h01 : Γ ⊢[PRAAx] cell A zero one ≐ cell B zero one)
    (h10 : Γ ⊢[PRAAx] cell A one zero ≐ cell B one zero)
    (h11 : Γ ⊢[PRAAx] cell A one one ≐ cell B one one) :
    Γ ⊢[PRAAx] same A B two two := by
  unfold same
  ipra_enter [hi] with [h00,h01,h10,h11] using [subst_cell]
  unfold SpreadMatrixTrace.row
  ipra_enter [hj] with [hi,h00,h01,h10,h11] using [subst_cell]
  ipra_rcases lt_two_cases hi as iz | io with [hj,h00,h01,h10,h11]
  · ipra_rcases lt_two_cases hj as jz | jo with [iz,h00,h01,h10,h11]
    · exact (cellc _ iz jz).eqTrans (h00.eqTrans (cellc _ iz jz).eqSymm)
    · exact (cellc _ iz jo).eqTrans (h01.eqTrans (cellc _ iz jo).eqSymm)
  · ipra_rcases lt_two_cases hj as jz | jo with [io,h00,h01,h10,h11]
    · exact (cellc _ io jz).eqTrans (h10.eqTrans (cellc _ io jz).eqSymm)
    · exact (cellc _ io jo).eqTrans (h11.eqTrans (cellc _ io jo).eqSymm)

/-! ### The Gram table of a frame with three rows -/

private theorem l02 : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
private theorem l12 : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!
private theorem l03 : Γ ⊢[PRAAx] lt (zero : PTm n) (succ two) := by ipra_le!
private theorem l13 : Γ ⊢[PRAAx] lt (one : PTm n) (succ two) := by ipra_le!
private theorem l23 : Γ ⊢[PRAAx] lt (two : PTm n) (succ two) := by ipra_le!

theorem gram_cell3 (A a b : PTm n) (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two) :
    Γ ⊢[PRAAx] cell (gram A (succ two) two) a b ≐
      qadd (qadd (qadd qzero (qmul (point (cell A zero a)) (cell A zero b)))
        (qmul (point (cell A one a)) (cell A one b))) (qmul (point (cell A two a)) (cell A two b)) := by
  have t : ∀ r : PTm n, (Γ ⊢[PRAAx] lt r (succ two)) →
      (Γ ⊢[PRAAx] inst2 scalarBody r (scalarData (adjoint A (succ two) two) A a b) ≐
        qmul (point (cell A r a)) (cell A r b)) :=
    fun r hr => (scalar_body_at _ _ _ _ _).eqTrans
      (qmul_congr (adjoint_at A (succ two) two r a hr ha) (.eqRefl _))
  have e0 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody one (scalarData (adjoint A (succ two) two) A a b) ≐
      qadd qzero (qmul (point (cell A zero a)) (cell A zero b)) :=
    (GaussianRationalFiniteSum.sum_succ scalarBody zero _).eqTrans
      (qadd_congr (GaussianRationalFiniteSum.sum_zero scalarBody _) (t zero l03))
  have e1 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody two (scalarData (adjoint A (succ two) two) A a b) ≐
      qadd (qadd qzero (qmul (point (cell A zero a)) (cell A zero b)))
        (qmul (point (cell A one a)) (cell A one b)) :=
    (GaussianRationalFiniteSum.sum_succ scalarBody one _).eqTrans (qadd_congr e0 (t one l13))
  have e2 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody (succ two) (scalarData (adjoint A (succ two) two) A a b) ≐
      qadd (qadd (qadd qzero (qmul (point (cell A zero a)) (cell A zero b)))
        (qmul (point (cell A one a)) (cell A one b))) (qmul (point (cell A two a)) (cell A two b)) :=
    (GaussianRationalFiniteSum.sum_succ scalarBody two _).eqTrans (qadd_congr e1 (t two l23))
  exact (right_map_cell (adjoint A (succ two) two) A two (succ two) two a b ha hb).eqTrans e2

theorem gram_value {A a b c0 c1 c2 d0 d1 d2 v : PTm n}
    (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two)
    (e0 : Γ ⊢[PRAAx] cell A zero a ≐ c0) (e1 : Γ ⊢[PRAAx] cell A one a ≐ c1)
    (e2 : Γ ⊢[PRAAx] cell A two a ≐ c2)
    (f0 : Γ ⊢[PRAAx] cell A zero b ≐ d0) (f1 : Γ ⊢[PRAAx] cell A one b ≐ d1)
    (f2 : Γ ⊢[PRAAx] cell A two b ≐ d2)
    (h : Γ ⊢[PRAAx] qadd (qadd (qadd qzero (qmul (point c0) d0)) (qmul (point c1) d1))
      (qmul (point c2) d2) ≐ v) :
    Γ ⊢[PRAAx] cell (gram A (succ two) two) a b ≐ v :=
  (gram_cell3 A a b ha hb).eqTrans ((qadd_congr (qadd_congr (qadd_congr (.eqRefl _)
    (qmul_congr (point_congr e0) f0)) (qmul_congr (point_congr e1) f1))
    (qmul_congr (point_congr e2) f2)).eqTrans h)

/-! ### The tables -/

/-- The Gaussian integer `a + b i`. -/
def gi (a b : PTm n) : PTm n := ofGaussian (code (ZT.ofNat a) (ZT.ofNat b)) one

def reEntry (r j : PTm n) : PTm n :=
  monus one r + j*(num 9*(r*monus two r) + num 64*monus r one)

def imEntry (r j : PTm n) : PTm n :=
  j*(num 9*monus one r + num 19*monus r one) + (r*monus two r)*monus one j

def blockValue (i j : PTm n) : PTm n := one + monus one i*monus one j + num 4619*(i*j)

theorem subst_gi {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (gi a b) = gi (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [gi,subst_ofGaussian,subst_code,ZT.subst,ZT.ofNat,one,PTm.subst_succ,PTm.subst_zero]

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

theorem gi_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] gi a b ≐ gi a' b' := by
  ipra_congr (gi (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_gi]

theorem primal_at (r j : PTm n) (hr : Γ ⊢[PRAAx] lt r (succ two)) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell primal r j ≐ gi (reEntry r j) (imEntry r j) := by
  refine (table_lookup _ _ _ _ _ _ hr hj).eqTrans ?_
  ipra_eval [inst3,primalBody,subst_gi,subst_reEntry,subst_imEntry]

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

private theorem natural_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h]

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
    (by unfold gi naturalPoint; ipra_gauss_eq)

theorem gram01 : Γ ⊢[PRAAx] cell (gram (primal : PTm n) (succ two) two) zero one ≐
    naturalPoint one :=
  gram_value l02 l12 primal00 primal10 primal20 primal01 primal11 primal21
    (by unfold gi naturalPoint; ipra_gauss_eq)

theorem gram10 : Γ ⊢[PRAAx] cell (gram (primal : PTm n) (succ two) two) one zero ≐
    naturalPoint one :=
  gram_value l12 l02 primal01 primal11 primal21 primal00 primal10 primal20
    (by unfold gi naturalPoint; ipra_gauss_eq)

theorem gram11 : Γ ⊢[PRAAx] cell (gram (primal : PTm n) (succ two) two) one one ≐
    naturalPoint (num 4620) :=
  gram_value l12 l12 primal01 primal11 primal21 primal01 primal11 primal21
    (by unfold gi naturalPoint; ipra_gauss_eq)

/-- **The trace block of the ordinary discriminant is the Gram table of the frame.** -/
theorem block_gram :
    Γ ⊢[PRAAx] same (block : PTm n) (gram primal (succ two) two) two two :=
  same_of_cells (block00.eqTrans gram00.eqSymm) (block01.eqTrans gram01.eqSymm)
    (block10.eqTrans gram10.eqSymm) (block11.eqTrans gram11.eqSymm)

#print axioms same_of_cells
#print axioms block_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrdinaryBlock
