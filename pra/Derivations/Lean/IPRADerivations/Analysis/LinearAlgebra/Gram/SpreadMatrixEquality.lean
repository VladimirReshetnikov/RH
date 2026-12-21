import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightMapCode
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadMatrixTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectorSymmetry

/-! Bounded matrix equalities for the two projections. Equality on
the indicated rectangle suffices for multiplication and trace, even
when the two codes have different entries outside that rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.Table (sameCells sameList sameCells_at coordinateTable coordinate_eq_iff)
open GaussianRationalConjugation (point_congr)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRightMapCode (right_map_of_cells right_map_compose)
open GaussianScalarColumnSelection (cell_congr)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at conjugate_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (A B N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift B) (Syn.shift i) (var 0))

def same (A B M N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ row (Syn.shift A) (Syn.shift B) (Syn.shift N) (var 0))

ipra_subst row [Syn.subst_shift,Syn.shift_subst]
ipra_subst same [Syn.subst_shift,Syn.shift_subst]

variable {A B C M N : PTm n}

private theorem same_eq : same A B M N = sameCells A B M N := by
  simp only [same, row, sameCells, sameList, cell, Syn.shift, subst_entry]

theorem read (h : Γ ⊢[PRAAx] same A B M N) {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell A i j ≐ cell B i j := by
  rw [same_eq] at h
  exact sameCells_at h hi hj

theorem same_iff_coordinates (A B M N : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (coordinateTable A M N ≐ coordinateTable B M N) (same A B M N) := by
  rw [same_eq]
  exact coordinate_eq_iff _ _ _ _

theorem flip (h : Γ ⊢[PRAAx] same A B M N) : Γ ⊢[PRAAx] same B A M N :=
  (same_iff_coordinates _ _ _ _).iffMp ((same_iff_coordinates _ _ _ _).iffMpr h).eqSymm

theorem chain (h : Γ ⊢[PRAAx] same A B M N) (g : Γ ⊢[PRAAx] same B C M N) :
    Γ ⊢[PRAAx] same A C M N :=
  (same_iff_coordinates _ _ _ _).iffMp (((same_iff_coordinates _ _ _ _).iffMpr h).eqTrans
    ((same_iff_coordinates _ _ _ _).iffMpr g))

theorem trace_eq (h : Γ ⊢[PRAAx] same A B M M) : Γ ⊢[PRAAx] tr A M ≐ tr B M := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_same]
  rw [diagonal_at,diagonal_at]
  exact read h hi hi

/-- A Gaussian product is a generated table. Equality of its entries
determines its code, even when the two inner dimensions differ. -/
theorem right_map_code {D K L : PTm n}
    (h : Γ ⊢[PRAAx] same (rightMap A B M N K) (rightMap C D M L K) M K) :
    Γ ⊢[PRAAx] rightMap A B M N K ≐ rightMap C D M L K := by
  rw [same_eq] at h
  exact GaussianRightMapCode.right_map_ext h

/-- Equal entries on both input rectangles give equal product codes. -/
theorem product_eq {D K : PTm n} (h : Γ ⊢[PRAAx] same A B M N)
    (g : Γ ⊢[PRAAx] same C D N K) : Γ ⊢[PRAAx] rightMap A C M N K ≐ rightMap B D M N K := by
  rw [same_eq] at h g
  exact right_map_of_cells h g

private theorem of_code (h : Γ ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx] same A B M N := by
  unfold same row
  ipra_enter [hi,hj] with [h]
  exact cell_congr h (.eqRefl _) (.eqRefl _)

theorem pre (X K : PTm n) (h : Γ ⊢[PRAAx] same A B M N) :
    Γ ⊢[PRAAx] same (rightMap X A K M N) (rightMap X B K M N) K N :=
  of_code (product_eq (of_code (.eqRefl _)) h)

theorem post (X K : PTm n) (h : Γ ⊢[PRAAx] same A B M N) :
    Γ ⊢[PRAAx] same (rightMap A X M N K) (rightMap B X M N K) M K :=
  of_code (product_eq h (of_code (.eqRefl _)))

theorem assoc (X Y Z L J K R : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (rightMap X Y L J K) Z L K R)
      (rightMap X (rightMap Y Z J K R) L J R) L R :=
  of_code (right_map_compose _ _ _ _ _ _ _)

theorem star (h : Γ ⊢[PRAAx] same A B M N) :
    Γ ⊢[PRAAx] same (adjoint A M N) (adjoint B M N) N M := by
  unfold same row
  ipra_enter [hi,hj] with [h] using [subst_same,subst_adjoint]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (read h hj hi)).eqTrans (adjoint_at _ _ _ _ _ hj hi).eqSymm)

theorem reverse_product (X Y L J K : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (rightMap X Y L J K) L K)
      (rightMap (adjoint Y J K) (adjoint X L J) K J L) K L := by
  unfold same row
  ipra_enter [hi,hj] using [subst_rightMap,subst_adjoint]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans (conjugate_product _ _ _ _ _ _ _ hj hi)

#print axioms reverse_product
#print axioms pre

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace
