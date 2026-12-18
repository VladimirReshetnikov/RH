import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSubprojectionEnergy

/-! # The moment on a subspace of a right invariant range

The columns may span only a portion of the original range. A
comparison of projectors suffices to use the original correlation
as an upper bound for the unnormalized moment. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (args permutation conjugation)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_symm)
open RationalFiniteSum (sum_monotone termwiseLE subst_term)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (orthProjector subst_orthProjector)
open RationalOrthogonalBasis (rationalLE_of_rationalEq_left)
open RationalProjectedEnergy (traceOverlap_le)
open RationalProjectedEnergy.Regular (kernel_correlation pointAction pointAction_at rightKernel subst_rightKernel)
open RationalSignedPairing (correlations correlation correlation_at)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f W s g z P : PTm n} {c : PTm 2}

def subrange (c : PTm 2) (P W s q p d f z : PTm n) :=
  let N := Simultaneous.total q p d f
  let K := rightKernel c N (args q p d f) z
  rangeKernel W P N s ⋏ orthProjector (identityMat N) P N ⋏
    orthProjector (identityMat N) K N ⋏ matEq (matMul K P N N N) P N N

ipra_subst subrange [subst_rangeKernel,subst_orthProjector,subst_rightKernel,subst_identityMat,
  subst_matEq,subst_matMul,Simultaneous.subst_total,Simultaneous.subst_args]

theorem subrange_energy (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] subrange c P W s q p d f z)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p d f)) :
    let N := Simultaneous.total q p d f
    let u := args q p d f
    let T := compressions (pointAction (permutation true))
    Γ ⊢[PRAAx] rationalLE (total (inst2 T g (orbitArgs q p d f W s)) s s)
      (multiply (natCode N) (inst2 (correlation conjugation c) g (RationalSignedPairing.args N u z))) := by
  dsimp only [orbitArgs]
  ipra_rw [compressions_at,pointAction_at] using [subst_total,subst_rationalLE,subst_compressed]
  dsimp only [subrange] at h
  ipra_rcases h as ⟨range,small,large,sub⟩
  refine rationalLE_of_rationalEq_left (rationalEq_symm (compression_energy _ range)) ?_
  exact rationalLE_congr (.eqRefl _) ((kernel_correlation c z hq hp hg).eqTrans
    (multiply_congr (.eqRefl _) (correlation_at _ _ _ _ _ _).eqSymm))
    (traceOverlap_le _ small large sub)

theorem subrange_moment (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] subrange c P W s q p d f z) :
    let N := Simultaneous.total q p d f
    let u := args q p d f
    let T := compressions (pointAction (permutation true))
    Γ ⊢[PRAAx] rationalLE (secondMoment T s N (orbitArgs q p d f W s))
      (multiply (natCode N) (correlations conjugation c N N u z)) := by
  intro N u T
  refine rationalLE_congr (.eqRefl _) (sum_homogeneous (correlation conjugation c) N
    (natCode N) (RationalSignedPairing.args N u z)) (sum_monotone _ _ _ _ _ ?_)
  dsimp only [termwiseLE,N,u,T]
  ipra_enter [hg] with [hq,hp,h] using [subst_subrange,subst_orbitArgs,
    Simultaneous.subst_total,Simultaneous.subst_args,subst_rationalLE,subst_term,
    RationalSignedPairing.subst_args,subst_natCode]
  exact rationalLE_congr (levelEnergy_at _ _ _ _).eqSymm (scaled_term _ _ _ _).eqSymm
    (subrange_energy hq hp h hg)

#print axioms subrange_energy
#print axioms subrange_moment

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
