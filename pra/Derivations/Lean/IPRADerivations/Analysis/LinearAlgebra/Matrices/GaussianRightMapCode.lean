import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarRectangularDeterminant
import IPRADerivations.Foundations.TableEntries
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition

/-! # Exact codes for rectangular Gaussian products

`rightMap` builds a sequence of row combinations. Both the outer
sequence and each row are generated, so copying the output rectangle
recovers the entire code. This lifts entrywise associativity to equality
of the two products, including when a dimension is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRightMapCode

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_ext)
open LeanProofs.IPRA.Foundations.Table
  (coordinate_of_table coordinateTable coordinate_row_at coordinate_at coordinate_congr subst_coordinateTable
    sameCells sameList list_ext table sameCells_at subst_sameCells coordinate_eq_iff coordinate_idempotent)
open GaussianRationalRightMapRank (rightMap right_map_row_at right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianScalarRectangularDeterminant
  (rectangularProduct subst_rectangularProduct rectangular_product_lookup)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coordinate_right_map (A B M N K : PTm n) :
    Γ ⊢[PRAAx] coordinateTable (rightMap A B M N K) M K ≐ rightMap A B M N K := by
  refine list_ext _ _ _ _ _ ?_
  unfold sameList
  ipra_enter [hi] using [subst_coordinateTable, subst_rightMap]
  refine sequence_ext _ _ _ _ _ _ _ (coordinate_row_at _ _ _ _ hi) (right_map_row_at _ _ _ _ _ _ hi) ?_
  ipra_enter [hj] with [hi] using [subst_coordinateTable, subst_rightMap]
  exact coordinate_at _ _ _ hi hj

/-- Equality of a table and a rectangular product can be proved cell by cell. -/
theorem table_eq_right_map (f : PTm 3) (M N K x A B : PTm n)
    (h : Γ ⊢[PRAAx] sameCells (table f M K x) (rightMap A B M N K) M K) :
    Γ ⊢[PRAAx] table f M K x ≐ rightMap A B M N K :=
  (coordinate_of_table _ _ _ _).eqSymm.eqTrans
    ((coordinate_congr h).eqTrans (coordinate_right_map _ _ _ _ _))

/-- The inner dimension of the product may differ from the square output size. -/
theorem right_map_rectangular (A B b m : PTm n) :
    Γ ⊢[PRAAx] rightMap A B m b m ≐ rectangularProduct A B b m := by
  refine (table_eq_right_map _ _ _ _ _ _ _ ?_).eqSymm
  unfold sameCells sameList
  ipra_enter [hi,hj] using [subst_rectangularProduct, subst_rightMap]
  exact (rectangular_product_lookup _ _ _ _ _ _ hi hj).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm

theorem right_map_square (A B m : PTm n) :
    Γ ⊢[PRAAx] rightMap A B m m m ≐ matrixProduct A B m :=
  right_map_rectangular A B m m

theorem right_map_congr {A A' B B' : PTm n} (M N K : PTm n)
    (ha : Γ ⊢[PRAAx] A ≐ A') (hb : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] rightMap A B M N K ≐ rightMap A' B' M N K := by
  ipra_congr (rightMap (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [ha, hb, .eqRefl M, .eqRefl N, .eqRefl K] using [subst_rightMap]

/-- Products with the same output dimensions are determined by their
entries, even when their inner dimensions differ. -/
theorem right_map_ext {A B C D M N K L : PTm n}
    (h : Γ ⊢[PRAAx] sameCells (rightMap A B M N K) (rightMap C D M L K) M K) :
    Γ ⊢[PRAAx] rightMap A B M N K ≐ rightMap C D M L K :=
  (coordinate_right_map A B M N K).eqSymm.eqTrans
    ((coordinate_congr h).eqTrans (coordinate_right_map C D M L K))

/-- To compute a leading rectangle, only the corresponding rows on the
left and columns on the right are needed. The inner dimension stays fixed. -/
theorem right_map_restrict {A B C D M N K m k : PTm n}
    (hm : Γ ⊢[PRAAx] le m M) (hk : Γ ⊢[PRAAx] le k K)
    (ha : Γ ⊢[PRAAx] sameCells A C m N) (hb : Γ ⊢[PRAAx] sameCells B D N k) :
    Γ ⊢[PRAAx] coordinateTable (rightMap A B M N K) m k ≐ rightMap C D m N k := by
  refine (coordinate_congr ?_).eqTrans (coordinate_right_map C D m N k)
  unfold sameCells sameList
  ipra_enter [hi,hj] with [hm,hk,ha,hb] using [subst_rightMap,subst_sameCells]
  refine (right_map_cell _ _ _ _ _ _ _ (lt_of_lt_of_le hi hm) (lt_of_lt_of_le hj hk)).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hl] with [hi,hj,ha,hb] using [subst_sameCells,subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (sameCells_at ha hi hl) (sameCells_at hb hl hj)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem right_map_of_cells {A B C D M N K : PTm n}
    (ha : Γ ⊢[PRAAx] sameCells A C M N) (hb : Γ ⊢[PRAAx] sameCells B D N K) :
    Γ ⊢[PRAAx] rightMap A B M N K ≐ rightMap C D M N K :=
  (coordinate_right_map A B M N K).eqSymm.eqTrans (right_map_restrict (le_refl M) (le_refl K) ha hb)

/-- Only the two indicated input rectangles can affect the product code. -/
theorem right_map_copy (A B M N K : PTm n) :
    Γ ⊢[PRAAx] rightMap (coordinateTable A M N) (coordinateTable B N K) M N K ≐
      rightMap A B M N K :=
  right_map_of_cells ((coordinate_eq_iff _ _ _ _).iffMp (coordinate_idempotent A M N))
    ((coordinate_eq_iff _ _ _ _).iffMp (coordinate_idempotent B N K))

/-- The two literal compositions have the same generated table code. -/
theorem right_map_compose (A B C M N K L : PTm n) :
    Γ ⊢[PRAAx] rightMap (rightMap A B M N K) C M K L ≐ rightMap A (rightMap B C N K L) M N L := by
  refine right_map_ext ?_
  unfold sameCells sameList
  ipra_enter [hi,hj] using [subst_rightMap]
  exact right_map_assoc_at _ _ _ _ _ _ _ _ _ hi hj

#print axioms coordinate_right_map
#print axioms right_map_rectangular
#print axioms right_map_square
#print axioms right_map_congr
#print axioms right_map_restrict
#print axioms right_map_copy
#print axioms right_map_compose

end LeanProofs.IPRA.Analysis.GaussianRightMapCode
