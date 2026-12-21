import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborInverseBound

/-! Equality on a rectangle determines the full code of a product.
All row lengths are fixed and the scalar dots are canonical. This
lets the group enumeration keep only codes X with X = X(YX). -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborProductCode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadOrthogonalProjector (product_canonical)
open SpreadMatrixTrace (same right_map_code)
open SpreadNeighborCancellation (equal subst_equal at_entry)
open SpreadNeighborInverseBound (normalize)
open SpreadNeighborLattice (inverse)
open SpreadInducedAction (right_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborProductCode
