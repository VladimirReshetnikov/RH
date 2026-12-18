import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalTraceDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Traces of powers on an invariant rational summand

The columns V intertwine the ambient operator U with T. A retraction L
gives the projector P = V L. Cyclicity then computes the traces of T
on the ambient space, even if the chosen complement is not invariant. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_id matTrace_mul_cyclic
  matTrace_congr_matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U P V L T b k U' P' V' L' T' b' k' : PTm n}

def restricted (U P V L T b k : PTm n) :=
  matEq (matMul U V b b k) (matMul V T b k k) b k ⋏
  matEq (matMul L V k b k) (identityMat k) k k ⋏
  matEq (matMul V L b k b) P b b

def projectedTrace (U P b i : PTm n) := matTrace (matMul (power U b i) P b b b) b

def sameProjectedTraces (U P b U' P' b' k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    rationalEq (projectedTrace (Syn.shift U) (Syn.shift P) (Syn.shift b) (succ (var 0)))
      (projectedTrace (Syn.shift U') (Syn.shift P') (Syn.shift b') (succ (var 0))))

ipra_subst restricted [subst_matEq,subst_matMul,subst_identityMat]
ipra_subst projectedTrace [subst_matTrace,subst_matMul,subst_power]
ipra_subst sameProjectedTraces [Syn.subst_shift,Syn.shift_subst,subst_projectedTrace,subst_rationalEq]

theorem power_intertwine (j : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul U V b b k) (matMul V T b k k) b k) :
    Γ ⊢[PRAAx] matEq (matMul (power U b j) V b b k) (matMul V (power T k j) b k k) b k := by
  ipra_binduct j using [subst_matEq,subst_matMul,subst_power]
  · ipra_rw [power_zero U b,power_zero T k] using [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_id_left _ _ _) (matEq_symm (matMul_id_right _ _ _))
  · ipra_step [ih] with [h] using [subst_matEq,subst_matMul,subst_power]
    ipra_scope i sh Δ
    ipra_rw [power_succ (sh U) (sh b) i,power_succ (sh T) (sh k) i] using [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right _ _ _ _ ih)
        (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
          (matEq_trans (matMul_congr_left _ _ _ _ h) (matMul_assoc _ _ _ _ _ _ _))))

theorem restricted_trace (j : PTm n) (h : Γ ⊢[PRAAx] restricted U P V L T b k) :
    Γ ⊢[PRAAx] projectedTrace U P b j ≐ matTrace (power T k j) k := by
  let X := power U b j
  let Y := power T k j
  have e := matEq_trans (matMul_congr_right X b b b (matEq_symm h.andE₂.andE₂))
    (matEq_trans (matEq_symm (matMul_assoc X V L b b k b))
      (matMul_congr_left L b k b (power_intertwine j h.andE₁)))
  refine (matTrace_congr_matEq e).eqTrans ((matTrace_mul_cyclic _ _ _ _).eqTrans ?_)
  exact matTrace_congr_matEq (matEq_trans (matEq_symm (matMul_assoc L V Y k b k k))
    (matEq_trans (matMul_congr_left Y k k k h.andE₂.andE₁) (matMul_id_left Y k k)))

theorem restricted_dimension (h : Γ ⊢[PRAAx] restricted U P V L T b k) :
    Γ ⊢[PRAAx] matTrace P b ≐ natCode k :=
  (matTrace_congr_matEq h.andE₂.andE₂).eqSymm.eqTrans ((matTrace_mul_cyclic _ _ _ _).eqTrans
    ((matTrace_congr_matEq h.andE₂.andE₁).eqTrans (matTrace_id _)))

theorem equal_dimensions (h : Γ ⊢[PRAAx] restricted U P V L T b k)
    (h' : Γ ⊢[PRAAx] restricted U' P' V' L' T' b' k')
    (e : Γ ⊢[PRAAx] rationalEq (matTrace P b) (matTrace P' b')) :
    Γ ⊢[PRAAx] k ≐ k' :=
  RationalOrthogonalBasis.natCode_inj
    (rationalEq_congr (restricted_dimension h) (restricted_dimension h') e)

theorem projected_at {i : PTm n} (e : Γ ⊢[PRAAx] sameProjectedTraces U P b U' P' b' k)
    (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] rationalEq (projectedTrace U P b (succ i)) (projectedTrace U' P' b' (succ i)) := by
  unfold sameProjectedTraces at e
  ipra_specialize e at i as v with [hi] using [subst_rationalEq,subst_projectedTrace]
  exact v

theorem restricted_traces (h : Γ ⊢[PRAAx] restricted U P V L T b k)
    (h' : Γ ⊢[PRAAx] restricted U' P' V' L' T' b' k)
    (e : Γ ⊢[PRAAx] sameProjectedTraces U P b U' P' b' k) :
    Γ ⊢[PRAAx] sameTraces T T' k := by
  unfold sameTraces
  ipra_enter [hi] with [h,h',e] using [subst_restricted,subst_sameProjectedTraces,subst_rationalEq,
    subst_matTrace,subst_power]
  exact rationalEq_congr (restricted_trace _ h) (restricted_trace _ h') (projected_at e hi)

theorem determinant_of_projected_traces (h : Γ ⊢[PRAAx] restricted U P V L T b k)
    (h' : Γ ⊢[PRAAx] restricted U' P' V' L' T' b' k)
    (e : Γ ⊢[PRAAx] sameProjectedTraces U P b U' P' b' k) :
    Γ ⊢[PRAAx] rationalEq (determinant T k) (determinant T' k) :=
  determinant_of_traces (restricted_traces h h' e)

#print axioms power_intertwine
#print axioms restricted_trace
#print axioms equal_dimensions
#print axioms determinant_of_projected_traces

end LeanProofs.IPRA.Analysis.RationalCyclicAction
