import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedTraces
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalPowerBounds.RationalPowerOrder

/-! # Scaling and adjoint transfer for projected and mixed traces

Two lemmas bridge an unscaled adjoint pair `Tp, Tm` with relation
`Tp Tm = d (I + c e)` to `RationalMixedTraceCut`:
* Scaling a matrix by `s` scales its `j`-th power and projected trace by `s^j`,
  preserving `sameProjectedTraces` and `mixedTests`.
* If `Tp, Tm` are `G`-adjoints and `P, Q` are `G`-self-adjoint matrices
  commuting with `G`-self-adjoint `A`, then `mixedTests` for `Tp` implies
  `mixedTests` for `Tm` directly without testing `Tm` separately. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_multiply_congr rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_trans)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left
  scaleMat_mul_right scaleMat_one scaleMat_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic
  matTrace_scale)
open RationalMetricTraceInequalities (isAdjointPair isAdjointPair_mul isAdjointPair_of_selfAdjoint
  isAdjointPair_power matTrace_of_adjointPair selfAdjoint subst_selfAdjoint selfAdjoint_power
  selfAdjoint_product)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding renaming power → spower, subst_power → subst_spower,
  power_zero → spower_zero, power_succ → spower_succ

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalCyclicAction

theorem power_scaleMat (s T m j : PTm n) :
    Γ ⊢[PRAAx] matEq (power (scaleMat s T m m) m j)
      (scaleMat (spower s j) (power T m j) m m) m m := by
  ipra_binduct j using [subst_matEq, subst_power, subst_scaleMat, subst_spower]
  · ipra_rw [power_zero, power_zero, spower_zero] using [subst_matEq, subst_scaleMat]
    exact matEq_symm (scaleMat_one (identityMat m) m m)
  · ipra_step [ih] using [subst_matEq, subst_power, subst_scaleMat, subst_spower]
    ipra_rw [power_succ, power_succ, spower_succ] using [subst_matEq, subst_scaleMat]
    exact ipra_chain matEq_trans
      [matMul_congr_right _ _ _ _ ih,
       scaleMat_mul_right _ _ _ _ _ _,
       scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left _ _ _ _ _ _),
       scaleMat_scaleMat _ _ _ _ _,
       scaleMat_congr_matEq (rationalEq_of_eq (RationalAlgebra.multiply_commutative _ _))
         (matEq_refl _ _ _)]

theorem projectedTrace_scaleMat (s T P m j : PTm n) :
    Γ ⊢[PRAAx] rationalEq (projectedTrace (scaleMat s T m m) P m j)
      (multiply (spower s j) (projectedTrace T P m j)) := by
  unfold projectedTrace
  have e : Γ ⊢[PRAAx] matEq (matMul (power (scaleMat s T m m) m j) P m m m)
      (scaleMat (spower s j) (matMul (power T m j) P m m m) m m) m m :=
    matEq_trans (matMul_congr_left P m m m (power_scaleMat s T m j))
      (scaleMat_mul_right (spower s j) (power T m j) P m m m)
  exact rationalEq_of_eq ((matTrace_congr_matEq e).eqTrans (matTrace_scale _ _ _))

theorem sameProjectedTraces_scaleMat {T P T' P' m k : PTm n} (s : PTm n)
    (h : Γ ⊢[PRAAx] sameProjectedTraces T P m T' P' m k) :
    Γ ⊢[PRAAx] sameProjectedTraces (scaleMat s T m m) P m (scaleMat s T' m m) P' m k := by
  unfold sameProjectedTraces
  ipra_enter [hj] with [h] using [subst_rationalEq, subst_projectedTrace, subst_scaleMat,
    subst_sameProjectedTraces]
  ipra_scope i sh Δ
  exact rationalEq_trans (projectedTrace_scaleMat (sh s) (sh T) (sh P) (sh m) (succ i))
    (rationalEq_trans
      (rationalEq_multiply_congr (rationalEq_refl _) (projected_at h hj))
      (rationalEq_symm (projectedTrace_scaleMat (sh s) (sh T') (sh P') (sh m) (succ i))))

theorem projectedTrace_of_adjointPair {G Tp Tm X m : PTm n}
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hX : Γ ⊢[PRAAx] selfAdjoint G X m)
    (hadj : Γ ⊢[PRAAx] isAdjointPair G Tp Tm m) (j : PTm n) :
    Γ ⊢[PRAAx] projectedTrace Tm X m j ≐ projectedTrace Tp X m j := by
  unfold projectedTrace
  have prod := isAdjointPair_mul (isAdjointPair_power j hadj) (isAdjointPair_of_selfAdjoint hX)
  exact (matTrace_mul_cyclic (power Tm m j) X m m).eqTrans (matTrace_of_adjointPair hGnz prod)

end RationalCyclicAction

namespace RationalEqualizerTrace

open RationalCyclicAction (commutes commute_power projectedTrace sameProjectedTraces
  sameProjectedTraces_scaleMat projectedTrace_of_adjointPair subst_power
  subst_projectedTrace subst_sameProjectedTraces)

variable {G A Tp Tm P Q m N K : PTm n}

theorem mixedTests_scaleMat (s : PTm n) (h : Γ ⊢[PRAAx] mixedTests A Tp P Q m N K) :
    Γ ⊢[PRAAx] mixedTests A (scaleMat s Tp m m) P Q m N K := by
  unfold mixedTests
  ipra_enter [hi] with [h] using [subst_sameProjectedTraces, subst_scaleMat, subst_matMul,
    subst_power, subst_mixedTests]
  exact sameProjectedTraces_scaleMat _ (mixedTests_at h hi)

theorem mixedTests_of_adjointPair
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hA : Γ ⊢[PRAAx] selfAdjoint G A m)
    (hP : Γ ⊢[PRAAx] selfAdjoint G P m) (hQ : Γ ⊢[PRAAx] selfAdjoint G Q m)
    (pa : Γ ⊢[PRAAx] commutes P A m) (qa : Γ ⊢[PRAAx] commutes Q A m)
    (hadj : Γ ⊢[PRAAx] isAdjointPair G Tp Tm m)
    (h : Γ ⊢[PRAAx] mixedTests A Tp P Q m N K) :
    Γ ⊢[PRAAx] mixedTests A Tm P Q m N K := by
  unfold mixedTests
  ipra_enter [hi] with [hGnz, hA, hP, hQ, pa, qa, hadj, h] using
    [subst_sameProjectedTraces, subst_matMul, subst_power, subst_mixedTests]
  ipra_scope i sh Δ
  have hpA := selfAdjoint_product hP (selfAdjoint_power i hA) (commute_power i pa)
  have hqA := selfAdjoint_product hQ (selfAdjoint_power i hA) (commute_power i qa)
  have src := mixedTests_at h hi
  unfold sameProjectedTraces
  ipra_enter [hj] with [hGnz, hpA, hqA, hadj, src] using
    [subst_rationalEq, subst_projectedTrace, subst_matMul, subst_power,
     subst_sameProjectedTraces, subst_selfAdjoint, RationalMetricTraceInequalities.subst_isAdjointPair]
  ipra_scope j sh₂ Δ₂
  exact RationalArgmin.rationalEq_congr
    (projectedTrace_of_adjointPair hGnz hpA hadj (succ j)).eqSymm
    (projectedTrace_of_adjointPair hGnz hqA hadj (succ j)).eqSymm
    (RationalCyclicAction.projected_at src hj)

#print axioms RationalCyclicAction.power_scaleMat
#print axioms RationalCyclicAction.projectedTrace_scaleMat
#print axioms RationalCyclicAction.sameProjectedTraces_scaleMat
#print axioms RationalCyclicAction.projectedTrace_of_adjointPair
#print axioms mixedTests_scaleMat
#print axioms mixedTests_of_adjointPair

end RationalEqualizerTrace

end LeanProofs.IPRA.Analysis
