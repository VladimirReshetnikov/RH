import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRangeEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelCorrelation

/-! # The moment of a compression to a right invariant range

Each translated energy is the group order times the corresponding
conjugation correlation. Summation is over every group element. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (args permutation conjugation)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (sum_ext termwiseEq subst_term)
open RationalProjectedEnergy.Regular (kernel_correlation pointAction pointAction_at)
open RationalSignedPairing (correlations correlation correlation_at)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f W s g z : PTm n} {c : PTm 2}

theorem rightRange_energy (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] rightRange c W s q p d f z)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p d f)) :
    let N := Simultaneous.total q p d f
    let u := args q p d f
    let T := compressions (pointAction (permutation true))
    Γ ⊢[PRAAx] rationalEq (total (inst2 T g (orbitArgs q p d f W s)) s s)
      (multiply (natCode N) (inst2 (correlation conjugation c) g (RationalSignedPairing.args N u z))) := by
  dsimp only [orbitArgs]
  ipra_rw [compressions_at,pointAction_at] using [subst_total,subst_rationalEq,subst_compressed]
  exact rationalEq_trans (compression_energy _ h) (rationalEq_of_eq
    ((kernel_correlation c z hq hp hg).eqTrans
      (multiply_congr (.eqRefl _) (correlation_at _ _ _ _ _ _).eqSymm)))

theorem rightRange_moment (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] rightRange c W s q p d f z) :
    let N := Simultaneous.total q p d f
    let u := args q p d f
    let T := compressions (pointAction (permutation true))
    Γ ⊢[PRAAx] secondMoment T s N (orbitArgs q p d f W s) ≐
      multiply (natCode N) (correlations conjugation c N N u z) := by
  intro N u T
  refine (sum_ext (levelEnergy T) (scaledBody (correlation conjugation c)) N _
    (pairT (natCode N) (RationalSignedPairing.args N u z)) ?_).eqTrans (sum_homogeneous _ _ _ _)
  dsimp only [termwiseEq,N,u,T]
  ipra_enter [hg] with [hq,hp,h] using [subst_rightRange,subst_orbitArgs,
    Simultaneous.subst_total,Simultaneous.subst_args,subst_rationalEq,subst_term,
    RationalSignedPairing.subst_args,subst_natCode]
  exact rationalEq_trans (rationalEq_of_eq (levelEnergy_at _ _ _ _))
    (rationalEq_trans (rightRange_energy hq hp h hg) (rationalEq_of_eq (scaled_term _ _ _ _).eqSymm))

#print axioms rightRange_energy
#print axioms rightRange_moment

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
