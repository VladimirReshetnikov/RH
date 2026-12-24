import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitWords
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRepresentativeUnique

/-! # One accepted word for each nonzero unit orbit below the cutoff

Encode the distinguished generator in a centered box large enough to
contain all selected columns. The unit witnesses take the original
column to the decoding of that word. Any other accepted word for an
associate has exactly the same numerical index. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalColumnSearch (read read_integer index count)
open RationalMatrixAlgebra (matEq matEq_symm)
open RationalColumnSearch (subst_index)
open RationalGaugeMinimum (balanceBound)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n} {R H t q : PTm n}

def orbitIndex (E e d D H X : PTm n) := index (representative E e d D X) d H

ipra_subst orbitIndex [subst_index,subst_representative]

theorem orbit_index_spec (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (h : Γ ⊢[PRAAx] le (norm E d X) t) (ht : Γ ⊢[PRAAx] le t (pw R d))
    (wide : Γ ⊢[PRAAx] le (balanceBound d D e * R) H) :
    let j := orbitIndex E e d D H X
    let u := generatorUnit E e d D X
    Γ ⊢[PRAAx] lt j (count d H) ⋏ (orbitWord E e d D (balanceBound d D e) t H j ≐ one) ⋏
      inversePair E e d u (unitInverse E e d u) ⋏ matEq (algMul E d X u) (read d H j) d one := by
  ipra_rcases selected_generator field base ie cap hd ix live as ⟨inv,iy,ly,eq,sy⟩
  have on := orbitBit_of_selected sy (le_congr eq.eqSymm (.eqRefl _) h) ly
  have box := accepted_index field.andE₁.andE₁ base ie iy hd on ht wide
  exact .andI box.andE₁ (.andI box.andE₂.andE₁ (.andI inv (matEq_symm box.andE₂.andE₂)))

theorem orbit_index_unique (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (hk : Γ ⊢[PRAAx] lt k (count d H))
    (on : Γ ⊢[PRAAx] orbitWord E e d D (balanceBound d D e) t H k ≐ one)
    (inv : Γ ⊢[PRAAx] inversePair E e d V W)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X V) (read d H k) d one) :
    Γ ⊢[PRAAx] orbitIndex E e d D H X ≐ k := by
  have iy := read_integer (Γ := Γ) d H k
  have sy := (orbitBit_spec base iy hd on).andE₁
  have same := representative_unique field base ie cap hd ix live iy sy inv eq
  exact unique_index (selected_generator field base ie cap hd ix live).andE₂.andE₁ hk same

#print axioms subst_orbitIndex
#print axioms orbit_index_spec
#print axioms orbit_index_unique

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
