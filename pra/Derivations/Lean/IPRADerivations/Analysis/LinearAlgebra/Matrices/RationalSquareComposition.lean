import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightMapCode
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SpecializeTactic

/-! Entrywise transport between the rational product and composition
of right maps. Matrix codes and rational representatives may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalSquareComposition

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell)

variable {n : ℕ}

def sameRow (A B m i : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift B) (Syn.shift i) (var 0))
ipra_subst sameRow [Syn.subst_shift,Syn.shift_subst]

end LeanProofs.IPRA.Analysis.RationalSquareComposition

namespace LeanProofs.IPRA.Analysis.RationalRectangularProduct

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell sameCells sameList)
open GaussianRightMapCode (table_eq_right_map)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open RationalGaussianEmbedding (embed)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem embedded (A B M N K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] embed (cell (rect A B M N K) i j) ≐
      cell (rightMap (matrix A M N) (matrix B N K) M N K) i j :=
  (embedded_dot A B M N K i j hi hj).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm

/-- Both sides are generated rectangular tables, so the codes agree. -/
theorem matrix_rect (A B M N K : PTm n) : Γ ⊢[PRAAx]
    matrix (rect A B M N K) M K ≐ rightMap (matrix A M N) (matrix B N K) M N K := by
  refine table_eq_right_map _ _ _ _ _ _ _ ?_
  unfold sameCells sameList
  ipra_enter [hi,hj] using [subst_matrix, subst_rect, subst_rightMap]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans (embedded _ _ _ _ _ _ _ hi hj)

open GaussianRightMapCode (right_map_of_cells right_map_compose)
open LeanProofs.IPRA.Foundations.Table (sameCells_at coordinate_eq_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalSquareComposition (sameRow subst_sameRow)

def same (A B M K : PTm n) := Fm.all (lt (var 0) (Syn.shift M) ⟶
  sameRow (Syn.shift A) (Syn.shift B) (Syn.shift K) (var 0))

ipra_subst same [subst_sameRow,Syn.subst_shift,Syn.shift_subst]

private theorem same_eq {A B M K : PTm n} : same A B M K = sameCells A B M K := by
  simp only [same, sameRow, sameCells, sameList, cell, Syn.shift, subst_entry]

theorem to_sameCells {A B M K : PTm n} (h : Γ ⊢[PRAAx] same A B M K) :
    Γ ⊢[PRAAx] sameCells A B M K := same_eq ▸ h

theorem get {A B M K i j : PTm n} (h : Γ ⊢[PRAAx] same A B M K)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) : Γ ⊢[PRAAx] cell A i j ≐ cell B i j :=
  sameCells_at (to_sameCells h) hi hj

private theorem coordinates (A B M K : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (Foundations.Table.coordinateTable A M K ≐ Foundations.Table.coordinateTable B M K)
      (same A B M K) := by
  rw [same_eq]
  exact coordinate_eq_iff _ _ _ _

theorem refl (A M K : PTm n) : Γ ⊢[PRAAx] same A A M K :=
  (coordinates _ _ _ _).iffMp (.eqRefl _)

theorem symm {A B M K : PTm n} (h : Γ ⊢[PRAAx] same A B M K) :
    Γ ⊢[PRAAx] same B A M K :=
  (coordinates _ _ _ _).iffMp ((coordinates _ _ _ _).iffMpr h).eqSymm

theorem trans {A B C M K : PTm n} (h : Γ ⊢[PRAAx] same A B M K) (k : Γ ⊢[PRAAx] same B C M K) :
    Γ ⊢[PRAAx] same A C M K :=
  (coordinates _ _ _ _).iffMp (((coordinates _ _ _ _).iffMpr h).eqTrans ((coordinates _ _ _ _).iffMpr k))

private theorem of_code {A B M K : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] same A B M K := by
  ipra_rw [h] using [subst_same]
  exact refl _ _ _

theorem multiply {A B C D M N K : PTm n}
    (h : Γ ⊢[PRAAx] same A B M N) (k : Γ ⊢[PRAAx] same C D N K) :
    Γ ⊢[PRAAx] same (rightMap A C M N K) (rightMap B D M N K) M K :=
  of_code (right_map_of_cells (to_sameCells h) (to_sameCells k))

theorem assoc (A B C M N K L : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (rightMap A B M N K) C M K L)
      (rightMap A (rightMap B C N K L) M N L) M L :=
  of_code (right_map_compose A B C M N K L)

theorem lift_rect (A B M N K : PTm n) :
    Γ ⊢[PRAAx] same (matrix (rect A B M N K) M K)
      (rightMap (matrix A M N) (matrix B N K) M N K) M K :=
  of_code (matrix_rect A B M N K)

#print axioms multiply
#print axioms assoc
#print axioms embedded
#print axioms matrix_rect

end LeanProofs.IPRA.Analysis.RationalRectangularProduct

namespace LeanProofs.IPRA.Analysis.RationalSquareComposition

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell)
open GaussianRationalRightMapRank (rightMap)
open RationalGaussianEmbedding (embed)
open RationalMatrixProductDeterminant (product)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def same (A B m : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  sameRow (Syn.shift A) (Syn.shift B) (Syn.shift m) (var 0))
def mul (A B m : PTm n) := rightMap A B m m m
def lift (A m : PTm n) := matrix A m m
ipra_subst same [Syn.subst_shift,Syn.shift_subst]
ipra_subst mul
ipra_subst lift

theorem get {A B m i j : PTm n} (h : Γ ⊢[PRAAx] same A B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell A i j ≐ cell B i j :=
  RationalRectangularProduct.get h hi hj

theorem refl (A m : PTm n) : Γ ⊢[PRAAx] same A A m :=
  RationalRectangularProduct.refl A m m

theorem symm {A B m : PTm n} (h : Γ ⊢[PRAAx] same A B m) :
    Γ ⊢[PRAAx] same B A m :=
  RationalRectangularProduct.symm h

theorem trans {A B C m : PTm n} (h : Γ ⊢[PRAAx] same A B m) (k : Γ ⊢[PRAAx] same B C m) :
    Γ ⊢[PRAAx] same A C m :=
  RationalRectangularProduct.trans h k

theorem assoc (A B C m : PTm n) :
    Γ ⊢[PRAAx] same (mul (mul A B m) C m) (mul A (mul B C m) m) m :=
  RationalRectangularProduct.assoc A B C m m m m

theorem compose {A B C D m : PTm n}
    (h : Γ ⊢[PRAAx] same A B m) (k : Γ ⊢[PRAAx] same C D m) :
    Γ ⊢[PRAAx] same (mul A C m) (mul B D m) m :=
  RationalRectangularProduct.multiply h k

theorem lift_product (A B m : PTm n) :
    Γ ⊢[PRAAx] same (lift (product A B m) m) (mul (lift A m) (lift B m) m) m :=
  RationalRectangularProduct.lift_rect A B m m m

theorem read {A B m i j : PTm n} (h : Γ ⊢[PRAAx] same (lift A m) (lift B m) m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell A i j) ≐ embed (cell B i j) :=
  (matrix_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans ((get h hi hj).eqTrans (matrix_lookup _ _ _ _ _ hi hj))

#print axioms lift_product
#print axioms assoc
#print axioms compose

end LeanProofs.IPRA.Analysis.RationalSquareComposition
