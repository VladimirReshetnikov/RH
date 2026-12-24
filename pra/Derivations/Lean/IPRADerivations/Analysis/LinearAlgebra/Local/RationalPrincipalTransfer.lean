import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeMembership

/-! # Principal ideals under a change of column encoding

Equal columns have the same regular matrix code. Conversely, two
selected columns generating the same principal ideal agree entrywise. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalCosetCode (latticeMem latticeMem_congr subst_latticeMem)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect integer_regular)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C t X Y Z : PTm n}

theorem samePrincipal_transport
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (px : Γ ⊢[PRAAx] le one (norm E d X))
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] samePrincipal E d X Y) (eq : Γ ⊢[PRAAx] matEq Y Z d one) :
    Γ ⊢[PRAAx] samePrincipal E d X Z := by
  refine .andI (latticeMem_congr (integer_regular base ix) px hd iy iz eq h.andE₁) ?_
  change Γ ⊢[PRAAx] latticeMem (regRep E d Z) d X
  ipra_rw [← regRep_code E eq] using [subst_latticeMem]
  exact h.andE₂

theorem selected_principal_unique (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (left : Γ ⊢[PRAAx] orbitBit E e d D C t X ≐ one)
    (right : Γ ⊢[PRAAx] orbitBit E e d D C t Y ≐ one)
    (same : Γ ⊢[PRAAx] samePrincipal E d X Y) :
    Γ ⊢[PRAAx] matEq X Y d one := by
  ipra_rcases orbitBit_spec base ix hd left as ⟨sx,_,live⟩
  ipra_rcases orbitBit_spec base iy hd right as ⟨sy,_,ly⟩
  have alg := field.andE₁.andE₁
  have px := norm_nonzero field live
  have eq := principal_norm_eq alg base ix px iy (norm_nonzero field ly) same
  have u := principal_unit alg ie base ix px iy same.andE₁ eq
  exact selected_unique field base ie cap hd ix iy live sx sy u.andE₁ u.andE₂

#print axioms samePrincipal_transport
#print axioms selected_principal_unique

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
