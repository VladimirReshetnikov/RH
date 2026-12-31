import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalKron
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCayleyFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorCayley

/-! # A single Cayley factor at one residue component

A projector S is needed only modulo p. Its product with its adjoint
must vanish at the same precision. These two properties suffice to
turn a small regular parameter X into an exact isometry on the full
trace space, by applying the trace construction to X ⊗ S. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat_matKron)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalLocalCayley (regular)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricAdjoint subst_metricAdjoint)
open RationalMatrixValuation (modAt subst_modAt orthogonal_kron_at)
open RationalProjectorPatch (positiveInv negativeInv subst_positiveInv subst_negativeInv
  projector_regular)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a C S h X P Q m : PTm n}

def slotProjector (p E a C S h : PTm n) :=
  let T := basisTraceGram E C h
  inRegAlg E a h S ⋏ integralRect p S h h ⋏ modAt p one (matMul S S h h h) S h h ⋏
    modAt p one (matMul S (metricAdjoint T S h) h h h) (zeroMat h h) h h

def slotFactor (p E C S h X P Q m : PTm n) :=
  traceFactor p E C m h (matKron X S m m h h)
    (positiveInv p X P S m h) (negativeInv p X Q S m h)

ipra_subst slotProjector [subst_inRegAlg,subst_integralRect,subst_modAt,subst_matMul,
  subst_metricAdjoint,subst_basisTraceGram,subst_zeroMat]
ipra_subst slotFactor [subst_traceFactor,subst_matKron,subst_positiveInv,subst_negativeInv]

theorem slot_isometry (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (s : Γ ⊢[PRAAx] slotProjector p E a C S h)
    (x : Γ ⊢[PRAAx] regular p X P Q m) :
    let A := slotFactor p E C S h X P Q m
    Γ ⊢[PRAAx] isometry E a (basisTraceGram E C h) m h A ⋏ integralRect p A (m*h) (m*h) :=
  trace_factor hp b (isBlockAlgMat_matKron X S E a m m h s.andE₁)
    (projector_regular hp x s.andE₂.andE₁ s.andE₂.andE₂.andE₁)
    (orthogonal_kron_at hp x.andE₁ x.andE₁ s.andE₂.andE₂.andE₂)

#print axioms subst_slotProjector
#print axioms subst_slotFactor
#print axioms slot_isometry

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
