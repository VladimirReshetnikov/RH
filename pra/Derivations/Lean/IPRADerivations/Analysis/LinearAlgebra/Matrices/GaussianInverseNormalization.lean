import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadInducedIdentity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixCancellation
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPullback

/-! # Normalizing Gaussian matrix inverses

An inverse `Y` of `X` can contain data outside its square. The product
`Y (X Y)` encodes an inverse using only the indicated rectangle.
For a product matrix `X`, the reverse normalization `X (Y X)` recovers
the entire code of `X`. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadMatrixTrace (same pre post chain star flip assoc reverse_product)
open SpreadMatrixCompression (column_star)
open SpreadOrthogonalProjector (adjoint gram)
open SpreadInducedAction (identity_of_same right_product)
open SpreadNeighborTraceForm (pull restored_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SpreadNeighborLattice

def inverse (F G N : PTm n) := identityCells (rightMap G F N N N) N ⋏
  identityCells (rightMap F G N N N) N

ipra_subst inverse [subst_identityCells,subst_rightMap]

variable {N F G H K : PTm n}

theorem product (a : Γ ⊢[PRAAx] identityCells (rightMap G F N N N) N)
    (b : Γ ⊢[PRAAx] identityCells (rightMap H K N N N) N) :
    Γ ⊢[PRAAx] identityCells (rightMap (rightMap G H N N N) (rightMap K F N N N) N N N) N :=
  identity_of_same (chain (assoc G H _ N N N N) (restored_product b G F)) a

end SpreadNeighborLattice

namespace SpreadNeighborInverseBound

open SpreadNeighborLattice (inverse)

def normalize (X Y N : PTm n) := rightMap Y (rightMap X Y N N N) N N N

ipra_subst normalize [subst_rightMap]

variable {X Y N S T I : PTm n}

theorem restored (h : Γ ⊢[PRAAx] inverse X Y N) :
    Γ ⊢[PRAAx] inverse X (normalize X Y N) N := by
  let B := rightMap X Y N N N
  refine .andI (identity_of_same ?_ h.andE₁) (identity_of_same ?_ h.andE₂)
  · exact chain (assoc Y B X N N N N)
      (chain (pre Y N (assoc X Y X N N N N)) (restored_product h.andE₂ Y X))
  · exact restored_product h.andE₁ X Y

theorem pull_same (X : PTm n) (h : Γ ⊢[PRAAx] same T S N N) :
    Γ ⊢[PRAAx] same (pull T X N) (pull S X N) N N :=
  pre (adjoint X N N) N (post X N h)

theorem trivial_pull (H L : PTm n) (h : Γ ⊢[PRAAx] identityCells I N) :
    Γ ⊢[PRAAx] same (pull (gram H L N) I N) (gram H L N) N N := by
  let A := adjoint I N N
  let T := gram H L N
  have r := right_product I (adjoint H L N) H N L N h
  have e := column_star (Γ := Γ) H L N
  exact chain (pre A N r) (chain (pre A N (flip e))
    (chain (flip (reverse_product T I N N N)) (chain (star r) e)))

end SpreadNeighborInverseBound

namespace SpreadNeighborProductCode

open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadOrthogonalProjector (product_canonical)
open SpreadMatrixTrace (right_map_code)
open SpreadNeighborCancellation (equal subst_equal at_entry)
open SpreadNeighborInverseBound (normalize)
open SpreadNeighborLattice (inverse)

theorem packed (A B : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (sequence A (Syn.shift N) (Syn.shift x)) (var 0) ≐
      entry (sequence B (Syn.shift N) (Syn.shift y)) (var 0))) :
    Γ ⊢[PRAAx] sequence A N x ≐ sequence B N y := by
  apply sequence_eq_of_entries
  simpa only [Syn.shift, subst_sequence] using h

variable {A B U V N i Y : PTm n}

@[deprecated_arg hi _hi (since := "2026-12-21")]
theorem row (h : Γ ⊢[PRAAx] same (rightMap A B N N N) (rightMap U V N N N) N N)
    (_hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (rightMap A B N N N) i ≐ entry (rightMap U V N N N) i :=
  entry_congr (right_map_code h) (.eqRefl i)

theorem identical (h : Γ ⊢[PRAAx] same (rightMap A B N N N) (rightMap U V N N N) N N) :
    Γ ⊢[PRAAx] rightMap A B N N N ≐ rightMap U V N N N :=
  right_map_code h

theorem recoded (h : Γ ⊢[PRAAx] equal (rightMap A B N N N) (rightMap U V N N N) N N) :
    Γ ⊢[PRAAx] rightMap A B N N N ≐ rightMap U V N N N := by
  refine identical ?_
  ipra_enter [hi,hj] with [h] using [subst_equal,subst_rightMap,subst_cell]
  exact (recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj)).eqSymm.eqTrans
    ((at_entry h hi hj).eqTrans (recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj)))

theorem fixed (h : Γ ⊢[PRAAx] inverse (rightMap A B N N N) Y N) :
    Γ ⊢[PRAAx] normalize Y (rightMap A B N N N) N ≐ rightMap A B N N N :=
  identical (right_product _ _ _ _ _ _ h.andE₁)

#print axioms recoded
#print axioms fixed

end SpreadNeighborProductCode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
