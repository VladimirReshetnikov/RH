import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOrbitRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularGaussian
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankZeroProduct

/-! # A Gaussian orbit bound independent of the final projection

The real dimension of the image of any operator on a two-copy
regular span is at most twice the group order. Use this upper bound
to test the complex second moment before computing the operator. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_nonnegative natCode_order)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selectedRank rank_dimensions)
open RationalMatrixAlgebra (identityMat)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (permutation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace GaussianMatrixEnergy

def ambientMoment (U : PTm 2) (G W N m s b u : PTm n) :=
  rationalLE (multiply (natCode (pw b (num 4)))
    (secondMoment (compressions U) s N (orbitData G W m s u)))
    (natCode ((pw b (num 4) + num 9)*s*s))

ipra_subst ambientMoment [RationalArgmin.subst_rationalLE,RationalArithmetic.subst_multiply,
  GaussianRationalSyntheticBounds.subst_natCode,subst_secondMoment,subst_orbitData,pw,subst_ap2]

theorem rankBound_of_ambient {U : PTm 2} {G W N m s v b u : PTm n}
    (hv : Γ ⊢[PRAAx] le v (N*two))
    (h : Γ ⊢[PRAAx] ambientMoment U G W N m s b u) :
    Γ ⊢[PRAAx] rankBound U G W N m s v b u := by
  let k := (pw b (num 4) + num 9)*s*s
  have up := multiply_monotone _ _ _ (natCode_nonnegative v) h
  refine transitive ?_ (natCode_order _ _ (mul_le_mul_right k hv))
  exact rationalLE_congr ((multiply_associative _ _ _).eqSymm.eqTrans
    (multiply_congr (natCode_multiply _ _) (.eqRefl _))) (natCode_multiply v k) up

#print axioms rankBound_of_ambient

end GaussianMatrixEnergy

namespace RationalProjectedEnergy.Regular

open GaussianMatrixEnergy (ambientMoment rankBound_of_ambient)

variable (e : Span n)

theorem Span.operator_rank_le (A : PTm n)
    (hq : Γ ⊢[PRAAx] le two e.q) (hp : Γ ⊢[PRAAx] le two e.p) :
    Γ ⊢[PRAAx] le (selectedRank e.metric A e.target e.target) e.rows := by
  have laws := e.laws hq hp
  exact le_trans (rank_dimensions A e.target laws.andE₂.andE₁ laws.andE₂.andE₂.andE₁).andE₁
    (rank_dimensions e.table e.cols (sym e.rows) (pivots e.rows)).andE₁

def ambientBound (W N s b w : PTm n) :=
  ambientMoment (pointAction (permutation true)) (identityMat N) W N N s b (pairT N w)

ipra_subst ambientBound [GaussianMatrixEnergy.subst_ambientMoment,RationalMatrixAlgebra.subst_identityMat]

theorem ambient_congr {W W' N s b w : PTm n} (eq : Γ ⊢[PRAAx] W ≐ W')
    (h : Γ ⊢[PRAAx] ambientBound W N s b w) :
    Γ ⊢[PRAAx] ambientBound W' N s b w := by
  ipra_rw [eq] at h using [subst_ambientBound]
  exact h

theorem Span.gaussian_of_ambient (A : PTm n) {W s b : PTm n}
    (hq : Γ ⊢[PRAAx] le two e.q) (hp : Γ ⊢[PRAAx] le two e.p)
    (hm : Γ ⊢[PRAAx] e.m ≐ two)
    (h : Γ ⊢[PRAAx] ambientBound W e.N s b e.args) :
    Γ ⊢[PRAAx] gaussianBound W e.N s (selectedRank e.metric A e.target e.target) b e.args :=
  rankBound_of_ambient (le_congr (.eqRefl _) ((congrMul hm (.eqRefl e.N)).eqTrans (mul_comm _ _))
    (e.operator_rank_le A hq hp)) h

#print axioms ambient_congr
#print axioms Span.operator_rank_le
#print axioms Span.gaussian_of_ambient

end RationalProjectedEnergy.Regular
end LeanProofs.IPRA.Analysis
