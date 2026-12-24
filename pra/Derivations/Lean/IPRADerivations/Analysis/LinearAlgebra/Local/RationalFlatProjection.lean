import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowFilter
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFlatRows

/-! # Removing the size coordinate on accepted positions

The graded enumeration serves the sieve. For counting, it is convenient
to group by class. A retained pair determines the omitted size. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

def eraseSize {n : ℕ} (e d D v z : PTm n) :=
  rawClass e d D v z * wordLimit e d D v + rawWord e d D v z

def restoreSize {n : ℕ} (E e d D v z : PTm n) :=
  let W := wordLimit e d D v
  rowPosition E e d D v (quo z W) (rem z W)

ipra_subst eraseSize [subst_rawClass,subst_wordLimit,subst_rawWord]
ipra_subst restoreSize [subst_rowPosition,quo,rem,subst_wordLimit]

variable {Γ : List (Fm PTm 1)} {E e d D v z : PTm 1}

theorem erase_size (ord : Γ ⊢[PRAAx] orderData E e d D)
    (on : Γ ⊢[PRAAx] rawBit E e d D v z ≐ one) :
    let y := eraseSize e d D v z
    Γ ⊢[PRAAx] lt y (classLimit d D * wordLimit e d D v) ⋏
      (flatBit E e d D v y ≐ one) ⋏ (restoreSize E e d D v y ≐ z) := by
  ipra_rcases raw_entry on as ⟨h,_,back⟩
  ipra_rcases flat_position ord h as ⟨hy,bit,hi,hk⟩
  refine .andI hy (.andI bit ?_)
  dsimp only [restoreSize]
  ipra_rw [hi,hk] using [subst_rowPosition]
  exact back

theorem restore_size (ord : Γ ⊢[PRAAx] orderData E e d D)
    (on : Γ ⊢[PRAAx] flatBit E e d D v z ≐ one) :
    let y := restoreSize E e d D v z
    Γ ⊢[PRAAx] lt y (rawLimit e d D v v) ⋏
      (rawBit E e d D v y ≐ one) ⋏ (eraseSize e d D v y ≐ z) := by
  ipra_rcases flat_entry on as ⟨h,back⟩
  ipra_rcases row_position ord h as ⟨hy,_,hi,hk⟩
  refine .andI hy (.andI (raw_position ord h) ?_)
  exact (congrAdd (congrMul hi (.eqRefl _)) hk).eqTrans back

#print axioms subst_eraseSize
#print axioms subst_restoreSize
#print axioms erase_size
#print axioms restore_size

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
