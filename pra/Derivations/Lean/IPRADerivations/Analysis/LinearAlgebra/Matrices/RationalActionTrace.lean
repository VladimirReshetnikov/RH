import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTargetAverage

/-! # Integral characters of rational finite actions

Let A have block columns M Uⱼ for a commuting idempotent M. For each i,
X = M Uᵢ factors through A and satisfies X A = A Q, where Q permutes
blocks. Passing to integral image coordinates expresses tr(X) as the
trace of an integer matrix. This needs neither an invariant lattice in
the input nor a choice of identity element in the enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_entry)
open RationalBlockProjection (permute permute_integer)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalIntegralBlocks (integerRect integer_mul integer_trace)
open RationalLocalClearing (integralWeights)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic)
open RationalProjectedEnergy (horizontal horizontal_action horizontal_selector leftAction subst_leftAction
  action_at preserves subst_preserves preserves_at)
open RationalSupMetric (denominatorOf)
open private integral_of_den_one from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Q m d : PTm n}

/-- If X maps into the column space of A and acts there via Q on the
generators, its trace is the trace of Q in split image coordinates. -/
theorem image_trace_eq (factor : Γ ⊢[PRAAx] matEq (matMul A B m d m) X m m)
    (action : Γ ⊢[PRAAx] matEq (matMul X A m m d) (matMul A Q m d d) m d) :
    let r := rank A m d
    let L := map A m d
    let H := sectionOf A m d
    Γ ⊢[PRAAx] matTrace X m ≐ matTrace (matMul (matMul L Q r d d) H r d r) r := by
  intro r L H
  let R := readMap A m d
  have split := (selected (Γ := Γ) A m d).andE₂.andE₂.andE₂
  have coords := read (Γ := Γ) A m d
  have RX := matEq_trans (matMul_congr_right R r m m (matEq_symm factor))
    (matEq_trans (matEq_symm (matMul_assoc R A B r m d m)) (matMul_congr_left B r d m coords))
  have fixed := matEq_trans (matMul_congr_right (matMul A H m d r) m r m RX)
    (matEq_trans (matEq_symm (matMul_assoc _ L B m r d m))
      (matEq_trans (matMul_congr_left B m d m split) factor))
  have move := matEq_trans (matMul_assoc R X A r m m d)
    (matEq_trans (matMul_congr_right R r m d action)
      (matEq_trans (matEq_symm (matMul_assoc R A Q r m d d)) (matMul_congr_left Q r d d coords)))
  refine (matTrace_congr_matEq fixed).eqSymm.eqTrans ((matTrace_mul_cyclic _ _ _ _).eqTrans ?_)
  exact matTrace_congr_matEq (matEq_trans (matEq_symm (matMul_assoc _ A H r m d r))
    (matMul_congr_left H r d r move))

theorem image_trace (factor : Γ ⊢[PRAAx] matEq (matMul A B m d m) X m m)
    (action : Γ ⊢[PRAAx] matEq (matMul X A m m d) (matMul A Q m d d) m d)
    (int : Γ ⊢[PRAAx] integerRect Q d d) :
    Γ ⊢[PRAAx] denominatorOf (matTrace X m) ≐ one := by
  have h := selected (Γ := Γ) A m d
  exact (denominatorOf_congr (image_trace_eq factor action)).eqTrans
    (integer_trace (integer_mul (integer_mul h.andE₁ int) h.andE₂.andE₁))

variable {U p q : PTm 2} {M N x w i ℓ : PTm n}

private theorem projected_action {Y : PTm n}
    (idem : Γ ⊢[PRAAx] idempotent M m)
    (comm : Γ ⊢[PRAAx] matEq (matMul M Y m m m) (matMul Y M m m m) m m)
    (action : Γ ⊢[PRAAx] matEq (matMul Y A m m d) (matMul A Q m d d) m d) :
    Γ ⊢[PRAAx] matEq (matMul (matMul M Y m m m) (matMul M A m m d) m m d)
      (matMul (matMul M A m m d) Q m d d) m d := by
  have fixed := matEq_trans (matMul_assoc M Y M m m m m)
    (matEq_trans (matMul_congr_right M m m m (matEq_symm comm))
      (matEq_trans (matEq_symm (matMul_assoc M M Y m m m m)) (matMul_congr_left Y m m m idem)))
  refine matEq_trans (matEq_symm (matMul_assoc _ M A m m m d)) ?_
  refine matEq_trans (matMul_congr_left _ _ _ _ fixed) ?_
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ action) (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))

theorem action_trace (idem : Γ ⊢[PRAAx] idempotent M m)
    (comm : Γ ⊢[PRAAx] preserves U M N m x)
    (action : Γ ⊢[PRAAx] leftAction U p q N m x w) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] denominatorOf (matTrace (matMul M (inst2 U i x) m m m) m) ≐ one := by
  have h := projected_action idem (preserves_at comm hi) (horizontal_action (action_at action hi))
  have factor := matEq_trans (matMul_assoc M (horizontal U m m N x) _ m m (N*m) m)
    (matMul_congr_right M m m m (horizontal_selector U m m x hi))
  exact image_trace factor h (permute_integer _ _ _)

theorem traceWeights_action (hp : Γ ⊢[PRAAx] prime ℓ) (idem : Γ ⊢[PRAAx] idempotent M m)
    (comm : Γ ⊢[PRAAx] preserves U M N m x)
    (action : Γ ⊢[PRAAx] leftAction U p q N m x w) :
    Γ ⊢[PRAAx] integralWeights ℓ (traceWeights U M m N x) N := by
  unfold integralWeights
  ipra_enter [hi] with [hp,idem,comm,action] using [subst_prime,subst_idempotent,subst_preserves,
    subst_leftAction,subst_traceWeights,subst_entry,RationalDeterminantPrimeIntegral.subst_integral]
  exact integral_of_den_one _ _ hp ((denominatorOf_congr (traceWeights_at U _ _ _ hi)).eqTrans
    (action_trace idem comm action hi))

#print axioms image_trace
#print axioms action_trace
#print axioms traceWeights_action

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
