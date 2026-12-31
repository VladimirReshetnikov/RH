import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelCoefficientBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCharacter

/-! # Integral coefficients of a scaled central idempotent

The translated projector has constant diagonal c(t), so its trace
is the group order times c(t). The translation is integral and
commutes with the idempotent. Its trace on the image is an integer. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total permutation)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalAlgebra (multiply_congr)
open RationalCyclicAction (translatedDiagonals)
open RationalGaussianEmbedding (bounded_embed_iff)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity)
open RationalIntegralProjection (projected_trace)
open RationalMatrixAlgebra (denominatorOf_congr subst_matMul)
open RationalMatrixTraceAndProjectors (subst_constantDiagonal matTrace_mul_cyclic trace_constant)
open RationalPermutationMatrix (select_integer)
open RationalSignedInteger (natCode_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f t w : PTm n} {c : PTm 2}

theorem translation_integer (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ht : Γ ⊢[PRAAx] lt t (total q p d f)) :
    let N := total q p d f
    let D := inst2 (action (permutation true)) t (data one N (args q p d f))
    Γ ⊢[PRAAx] integerRect D (one*N) (one*N) := by
  dsimp only
  ipra_rw [eval_action] using [subst_integerRect]
  exact select_integer (inverse_copies one hq hp ht).andE₁ (integer_identity _)

theorem scaled_coefficient_integer (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (pr : Γ ⊢[PRAAx] idempotent (centralKernel c (total q p d f) (args q p d f) w) (total q p d f))
    (ht : Γ ⊢[PRAAx] lt t (total q p d f)) :
    Γ ⊢[PRAAx] denominatorOf (scaledCoefficient c (total q p d f) t w) ≐ one := by
  let N := total q p d f
  let P := centralKernel c N (args q p d f) w
  let D := inst2 (action (permutation true)) t (data one N (args q p d f))
  have idem : Γ ⊢[PRAAx] idempotent P (one*N) := by
    ipra_rw [one_mul N] using [subst_idempotent]
    exact pr
  have commute := preserves_at (central_laws c d f w hq hp).andE₁ ht
  have integral := projected_trace idem commute (translation_integer hq hp ht)
  have diag := diagonal_law hq hp (central_coefficients hq hp hc)
  ipra_specialize diag at t as e with [ht] using
    [translatedDiagonals,subst_constantDiagonal,subst_matMul,subst_inst2]
  have tr := (matTrace_mul_cyclic P D (one*N) (one*N)).eqTrans (trace_constant e)
  have scale := tr.eqTrans (multiply_congr (natCode_congr (one_mul N)) (.eqRefl _))
  exact (denominatorOf_congr scale.eqSymm).eqTrans integral

theorem scaled_coefficient_height (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (pr : Γ ⊢[PRAAx] idempotent (centralKernel c (total q p d f) (args q p d f) w) (total q p d f))
    (sym : Γ ⊢[PRAAx] symmetric (centralKernel c (total q p d f) (args q p d f) w) (total q p d f))
    (ht : Γ ⊢[PRAAx] lt t (total q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] le (zabs (numeratorOf (scaledCoefficient c N t w))) N := by
  intro N
  have h := (bounded_embed_iff _ N (le_refl one)).iffMp (kernel_coefficient_bound hq hp pr sym ht)
  ipra_rw [scaled_coefficient_integer hq hp hc pr ht] at h
  exact le_congr (Common.mul_one_right _) (Common.mul_one_right N) h

#print axioms translation_integer
#print axioms scaled_coefficient_integer
#print axioms scaled_coefficient_height

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
