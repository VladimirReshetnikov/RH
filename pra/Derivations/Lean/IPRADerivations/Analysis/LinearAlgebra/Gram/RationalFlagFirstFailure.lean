import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagSignTwist
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagProbeSearch

/-! # One sign law suffices on a nonzero contribution

Only the first failed position can require a motion. In particular,
the sample representation may be chosen after the bounded search. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockTriangular (zeroMat)
open RationalCayley (perpendicular)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C G A B u s h M m : PTm n}

theorem probes_of_first_sign (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (trace : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (form : Γ ⊢[PRAAx] isBlockHermitian E a C u h G)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G (u*h)))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h B)
    (kept : Γ ⊢[PRAAx] neg (matEq M (zeroMat m m) m m)) :
    let H := traceForm (basisTraceGram E C h) G u h
    let j := failedProbe A B u s h
    (Γ ⊢[PRAAx] perpendicular H A A (u*h) (s*h) (s*h+h)) →
    (Γ ⊢[PRAAx] perpendicular H B B (u*h) (s*h) (s*h+h)) →
    (Γ ⊢[PRAAx] lt j s ⟶ signTwistAt E a H A B u j h M m) →
    (Γ ⊢[PRAAx] fieldProbes A B u s h) := by
  intro H j pa pb law
  apply (tested_all A B u s h).iffMp
  ipra_rcases eq_or_ne j s as hit | miss with [field,star,trace,form,nz,ha,hb,kept,pa,pb,law]
  · exact hit
  have bad := first_failure miss
  have pos := bad.andE₁
  have step : neg (j ≐ s) :: Γ ⊢[PRAAx] lt (j+one) (s+one) := by ipra_le! with [pos]
  obtain ⟨both,eq⟩ := probe_shear field ha hb step
  have test := test_of_sign star trace form nz ha pos both kept pa pb (law.impE pos)
  apply Prf.botE _
  apply bad.andE₂.impE
  rw [eq]
  exact test

#print axioms probes_of_first_sign

end LeanProofs.IPRA.Analysis.RationalTailSystem
