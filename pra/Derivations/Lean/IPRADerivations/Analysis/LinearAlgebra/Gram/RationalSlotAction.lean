import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCayleyKronSlot
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSlotSkew
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCayleyReading

/-! # Action of a lifted Cayley transform on residue rows

Read the trace-space isometry through a row L which kills the
adjoint of S. At a row fixed by S the small transform survives.
At a row killed by S the transform acts as the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat_matKron)
open RationalBlockTriangular (zeroMat)
open RationalKroneckerProduct (matKron)
open RationalLocalCayley (regular transform transform_intertwinesAt transform_fixedAt)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricAdjoint)
open RationalMatrixValuation (modAt intertwinesAt orthogonal_kron_at)
open RationalProjectorPatch (positiveInv negativeInv projector_regular)
open RationalSplitColumn (readRow)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a C S h X P Q m L : PTm n}

theorem slot_regular (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (s : Γ ⊢[PRAAx] slotProjector p E a C S h)
    (x : Γ ⊢[PRAAx] regular p X P Q m) :
    let M := matKron X S m m h h
    let U := positiveInv p X P S m h
    let V := negativeInv p X Q S m h
    Γ ⊢[PRAAx] regular p (traceSkew E C m h M) (tracePlus p E C m h M U V)
      (traceMinus p E C m h M U V) (m*h) :=
  trace_skew_regular hp b (isBlockAlgMat_matKron X S E a m m h s.andE₁)
    (projector_regular hp x s.andE₂.andE₁ s.andE₂.andE₂.andE₁)
    (orthogonal_kron_at hp x.andE₁ x.andE₁ s.andE₂.andE₂.andE₂)

theorem slot_hit (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (s : Γ ⊢[PRAAx] slotProjector p E a C S h)
    (x : Γ ⊢[PRAAx] regular p X P Q m)
    (act : Γ ⊢[PRAAx] modAt p one (matMul L S one h h) L one h)
    (adj : Γ ⊢[PRAAx] modAt p one (matMul L (metricAdjoint (basisTraceGram E C h) S h)
      one h h) (zeroMat one h) one h) :
    Γ ⊢[PRAAx] intertwinesAt p one (readRow m h L) (transform X Q m)
      (slotFactor p E C S h X P Q m) m (m*h) :=
  transform_intertwinesAt hp x (slot_regular hp b s x) (slot_skew_hit hp x.andE₁ act adj)

theorem slot_miss (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (s : Γ ⊢[PRAAx] slotProjector p E a C S h)
    (x : Γ ⊢[PRAAx] regular p X P Q m)
    (kill : Γ ⊢[PRAAx] modAt p one (matMul L S one h h) (zeroMat one h) one h)
    (adj : Γ ⊢[PRAAx] modAt p one (matMul L (metricAdjoint (basisTraceGram E C h) S h)
      one h h) (zeroMat one h) one h) :
    let W := readRow m h L
    Γ ⊢[PRAAx] modAt p one (matMul W (slotFactor p E C S h X P Q m) m (m*h) (m*h))
      W m (m*h) :=
  transform_fixedAt hp (slot_regular hp b s x) (slot_skew_zero hp x.andE₁ kill adj)

#print axioms slot_regular
#print axioms slot_hit
#print axioms slot_miss

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
