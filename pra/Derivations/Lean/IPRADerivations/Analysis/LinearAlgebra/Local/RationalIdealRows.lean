import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRescaledRows

/-! # Rows of a full ideal at a relative norm cutoff

Membership supplies integral coordinates for multiplication by the
member. Their absolute determinant is the relative size used both
to bound an accepted row and to locate the row of a given member. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalGaugeMinimum (balanceBound)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalOrthogonalBasis (vecZero)

section Coordinates

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A X : PTm n}

theorem ideal_relative_size (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mem : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] relativeSize E A d X ≐ weight (idealCoordinates E A d X) d := by
  have f := fullIdeal_factor ord a ix mem
  exact relative_size ord.andE₂.andE₁ a.andE₁ a.andE₂.andE₁ ix f.andE₁ f.andE₂

theorem ideal_relative_exact (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mem : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] weight A d * relativeSize E A d X ≐ norm E d X := by
  have f := fullIdeal_factor ord a ix mem
  exact relative_exact ord.andE₂.andE₁ a.andE₁ a.andE₂.andE₁ ix f.andE₁ f.andE₂

end Coordinates

variable {Γ : List (Fm PTm 1)} {E e d D C A X v k : PTm 1}

theorem ideal_row_size (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (hit : Γ ⊢[PRAAx] inst2 (memberRows E e d D C v A) k (var 0) ≐ one) :
    let s := relativeSize E A d (rowValue d C v A k)
    Γ ⊢[PRAAx] le one s ⋏ le s v := by
  have base := ord.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have row := row_spec base hd hit
  have f := fullIdeal_factor ord a row.andE₁ row.andE₂.andE₁
  exact row_size ord.andE₁ base hd a.andE₁ a.andE₂.andE₁ hit f.andE₁ f.andE₂

theorem ideal_row_index (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mem : Γ ⊢[PRAAx] latticeMem A d X) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (h : Γ ⊢[PRAAx] le (relativeSize E A d X) v) :
    let C := balanceBound d D e
    let j := memberIndex E e d D A (rowRadius d C v) X
    let Y := rowValue d C v A j
    Γ ⊢[PRAAx] lt j (rowLimit d C v A) ⋏
      (inst2 (memberRows E e d D C v A) j (var 0) ≐ one) ⋏
      samePrincipal E d X Y ⋏ (relativeSize E A d Y ≐ relativeSize E A d X) := by
  have f := fullIdeal_factor ord a ix mem
  unfold orderData at ord
  ipra_rcases ord as ⟨field,base,ie,cap,hd⟩
  exact row_index field base ie cap hd a.andE₁ a.andE₂.andE₁ ix live f.andE₁ f.andE₂ h

#print axioms ideal_relative_size
#print axioms ideal_relative_exact
#print axioms ideal_row_size
#print axioms ideal_row_index

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
