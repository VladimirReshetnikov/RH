import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalEquality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectionUnique

/-! # Counting principal ideals using the selected words

Equality of principal ideals is mutual membership. Each nonzero
generator under the cutoff gives an accepted word for its ideal,
and two accepted words for the same ideal have equal indices.
There is no second enumeration of ideals. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalColumnSearch (read read_integer read_injective count)
open RationalGaugeMinimum (balanceBound)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y H R t j k : PTm n}

theorem principal_index_spec (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (h : Γ ⊢[PRAAx] le (norm E d X) t) (ht : Γ ⊢[PRAAx] le t (pw R d))
    (wide : Γ ⊢[PRAAx] le (balanceBound d D e * R) H) :
    let j := orbitIndex E e d D H X
    Γ ⊢[PRAAx] lt j (count d H) ⋏ (orbitWord E e d D (balanceBound d D e) t H j ≐ one) ⋏
      samePrincipal E d X (read d H j) := by
  ipra_rcases orbit_index_spec field base ie cap hd ix live h ht wide as ⟨inside,on,inv,eq⟩
  exact .andI inside (.andI on (samePrincipal_of_unit field.andE₁.andE₁ ie base ix
    (norm_nonzero field live) (read_integer d H _) hd inv eq))

theorem principal_word_unique (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (hj : Γ ⊢[PRAAx] lt j (count d H)) (hk : Γ ⊢[PRAAx] lt k (count d H))
    (left : Γ ⊢[PRAAx] orbitWord E e d D C t H j ≐ one)
    (right : Γ ⊢[PRAAx] orbitWord E e d D C t H k ≐ one)
    (same : Γ ⊢[PRAAx] samePrincipal E d (read d H j) (read d H k)) :
    Γ ⊢[PRAAx] j ≐ k := by
  have ix := read_integer (Γ := Γ) d H j
  have iy := read_integer (Γ := Γ) d H k
  have l := orbitBit_spec base ix hd left
  have r := orbitBit_spec base iy hd right
  have px := norm_nonzero field l.andE₂.andE₂
  have py := norm_nonzero field r.andE₂.andE₂
  have alg := field.andE₁.andE₁
  have eq := principal_norm_eq alg base ix px iy py same
  have u := principal_unit alg ie base ix px iy same.andE₁ eq
  exact read_injective hj hk (selected_unique field base ie cap hd ix iy l.andE₂.andE₂
    l.andE₁ r.andE₁ u.andE₁ u.andE₂)

#print axioms principal_index_spec
#print axioms principal_word_unique

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
