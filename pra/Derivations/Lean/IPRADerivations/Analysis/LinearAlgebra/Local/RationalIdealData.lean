import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetySearch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealList

/-! # Orders and full integral ideals

The order is given by the integral structure constants of a field and
an integral identity. A full ideal has an integral basis, positive
index and stability under the basis actions of the order. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open RationalCosetCode (sameLattice latticeMem)
open RationalMatrixAlgebra (matEq matMul)
open RationalStarAlgebraTraceForm (regRep)
open RationalDeterminantFamily (boundedEntries subst_boundedEntries)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerBasis integerRect subst_integerBasis subst_integerRect)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B X b U V j : PTm n}

def orderData (E e d D : PTm n) :=
  isRatField E e d ⋏ integerBasis E d ⋏ integerRect e d one ⋏ boundedEntries E d d D ⋏ le one d

def fullIdeal (E A d : PTm n) :=
  integerRect A d d ⋏ le one (weight A d) ⋏ stableLattice E A d

ipra_subst orderData [subst_isRatField,subst_integerBasis,subst_integerRect,subst_boundedEntries]
ipra_subst fullIdeal [subst_integerRect,subst_weight,subst_stableLattice]

theorem fullIdeal_of_entry (hit : Γ ⊢[PRAAx] idealBit E d D j ≐ one) :
    Γ ⊢[PRAAx] fullIdeal E (RationalLevelResidue.candidate (shortBound d D) d j) d := by
  ipra_rcases ideal_entry hit as ⟨ib,pb,stable,_⟩
  exact ipra_and [ib,pb,stable]

theorem fullIdeal_factor (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mem : Γ ⊢[PRAAx] latticeMem A d X) :
    let T := idealCoordinates E A d X
    Γ ⊢[PRAAx] integerRect T d d ⋏ matEq (matMul A T d d d) (regRep E d X) d d := by
  unfold orderData at ord
  ipra_rcases ord as ⟨field,base,_,_,hd⟩
  exact ideal_factor field.andE₁ base a.andE₁ a.andE₂.andE₁ hd a.andE₂.andE₂ ix mem

theorem equivalent_of_span (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (z : Γ ⊢[PRAAx] fullIdeal E B d)
    (hb : Γ ⊢[PRAAx] le one b) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaleMat (natCode b) A d d) d U V) :
    Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one := by
  unfold orderData at ord
  ipra_rcases ord as ⟨field,base,ie,cap,hd⟩
  exact homothetyBit_of_span field base ie cap hd a.andE₁ a.andE₂.andE₁
    z.andE₁ z.andE₂.andE₁ z.andE₂.andE₂ hb live span

#print axioms subst_orderData
#print axioms subst_fullIdeal
#print axioms fullIdeal_of_entry
#print axioms fullIdeal_factor
#print axioms equivalent_of_span

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
