import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantFamily
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalSpectralBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnEntries
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldIndexReduction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingBasis

/-! # A norm bound from the entries of the basis multiplication matrices

Each column of the regular representation is a basis matrix applied to
the coordinate vector. The matrix product and the determinant estimate
each contribute one factor of the dimension before taking the power. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalDeterminantFamily (boundedEntries subst_boundedEntries bounded_at)
open RationalEmbeddedLength (entries subst_entries subst_column column_of_colVec entries_congr entries_mul)
open RationalIntegralBlocks (integerBasis subst_integerBasis integer_regular subst_integerRect)
open RationalSpectralBound (weight_bound)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg regRep subst_regRep)
open RationalSymmetricProduct (regular_col)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m X d r C : PTm n}

theorem regular_entries (alg : Γ ⊢[PRAAx] isCommRatAlg E e m)
    (cap : Γ ⊢[PRAAx] boundedEntries E m m d) (hx : Γ ⊢[PRAAx] entries X m one r) :
    Γ ⊢[PRAAx] entries (regRep E m X) m m (m*(d*r)) := by
  unfold entries
  ipra_enter [hj] with [alg,cap,hx] using
    [subst_column,subst_regRep,subst_isCommRatAlg,subst_boundedEntries,subst_entries]
  have sym := RationalCommutingBasis.symmetric alg.andE₁.andE₁ alg.andE₂ hj
  exact column_of_colVec (entries_congr (regular_col _ sym hj) (entries_mul (bounded_at cap hj) hx))

theorem box_of_entries (r : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (cap : Γ ⊢[PRAAx] boundedEntries E m m d)
    (small : Γ ⊢[PRAAx] le (pw (m*m*d) m) C) :
    Γ ⊢[PRAAx] box E m C r := by
  unfold box
  ipra_enter [ix,hx] with [alg,base,cap,small] using [subst_integerRect,subst_entries,subst_norm,
    subst_isCommRatAlg,subst_integerBasis,subst_boundedEntries,pw,subst_ap2]
  have h := weight_bound (integer_regular base ix) (regular_entries alg cap hx)
  refine le_trans (le_congr (.eqRefl _) ?_ h) (mul_le_mul_right _ small)
  exact (congrAp2 powF (.eqRefl _) ((mul_assoc _ _ _).eqSymm.eqTrans
    (mul_assoc _ _ _).eqSymm)).eqTrans (pw_mul_bases _ _ _)

#print axioms regular_entries
#print axioms box_of_entries

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
