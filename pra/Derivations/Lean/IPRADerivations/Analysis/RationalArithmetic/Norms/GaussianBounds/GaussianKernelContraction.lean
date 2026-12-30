import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianKernelComparison
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianContractionScale

/-! # Contraction under two approximate kernel identities

Write S for the total weight allowance. The difference of the
inner sums costs 8 S per sample against the reference magnitude.
The two aggregate errors each cost 4 S per sample against the
tolerance. If the tolerance is at most the reference magnitude,
a denominator of 32 S suffices for contraction. -/

set_option autoImplicit false
set_option maxHeartbeats 1770000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianFiniteSumSquaredNorm (timesCount subst_timesCount)
open GaussianRationalMetric (bounded distanceBounded qnormSq squaredTolerance
  subst_bounded subst_distanceBounded)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P A D C g t : PTm 2}
  {N M x L y w S B T : PTm n}

def kernelTest (P A D C g t : PTm 2) (N M x L y w S B T : PTm n) :=
  let E := N*(two*(two*S))*B
  comparisons P A D C g t N M x L y S ⋏
    distanceBounded (timesCount N w) (kernelSum P A t N M x) E (L*T) ⋏
    bounded (kernelSum P D t N M x) E (L*T)

ipra_subst kernelTest [subst_comparisons,subst_distanceBounded,subst_timesCount,
  subst_kernelSum,subst_bounded,PTm.subst_mul,InductTactics.subst_two]

theorem kernel_contraction (hn : Γ ⊢[PRAAx] le one N) (ht : Γ ⊢[PRAAx] le one T)
    (hl : Γ ⊢[PRAAx] le one L) (room : Γ ⊢[PRAAx] le (two*(two*(two*(two*(two*S))))) L)
    (hy : Γ ⊢[PRAAx] rationalLE (squaredTolerance B T) (qnormSq y))
    (h : Γ ⊢[PRAAx] kernelTest P A D C g t N M x L y w S B T) :
    Γ ⊢[PRAAx] rationalLE (add (qnormSq w) (qnormSq w)) (qnormSq y) := by
  refine comparison_contraction hn ht hl hy (kernel_differences hl h.andE₁)
    h.andE₂.andE₁ h.andE₂.andE₂ ?_
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left N room)

#print axioms kernel_contraction

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
