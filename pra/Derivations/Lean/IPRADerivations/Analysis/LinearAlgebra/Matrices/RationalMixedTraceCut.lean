import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorSeparation

/-! # A finite mixed-trace criterion for comparison after a cut

Let TS = I + ce with c positive and e idempotent. The self-adjoint
operator A commutes with T and S. The marks P and Q are idempotents
commuting with all three operators. Compare tr(Tʲ P Aⁱ) and tr(Tʲ Q Aⁱ)
and the analogous S traces for 0 ≤ i ≤ 2m⁴ and 1 ≤ j ≤ m².

Then tr(eP Aⁱ) = tr(eQ Aⁱ) for every i. The two right factors in the
tensor proof are eP and eQ. Neither a splitting field nor disjointness
of the marks is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (power power_zero sameProjectedTraces subst_projectedTrace)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A T S e c P Q m N : PTm n}

def cutComparison (G A T S e c P Q m N : PTm n) :=
  cutSystem G A T S e c m ⋏ cutMark A T S P m ⋏ cutMark A T S Q m ⋏
  le (cutDepth A m) N ⋏ mixedTests A T P Q m N (m*m) ⋏ mixedTests A S P Q m N (m*m)

ipra_subst cutComparison [subst_cutSystem,subst_cutMark,subst_cutDepth,subst_mixedTests,PTm.subst_mul]

theorem cutComparison_of_mixed (h : Γ ⊢[PRAAx] cutSystem G A T S e c m)
    (p : Γ ⊢[PRAAx] cutMark A T S P m) (q : Γ ⊢[PRAAx] cutMark A T S Q m)
    (t : Γ ⊢[PRAAx] mixedTests A T P Q m (succ (((m*m)*(m*m))*two)) (m*m))
    (s : Γ ⊢[PRAAx] mixedTests A S P Q m (succ (((m*m)*(m*m))*two)) (m*m)) :
    Γ ⊢[PRAAx] cutComparison G A T S e c P Q m (succ (((m*m)*(m*m))*two)) :=
  .andI h (.andI p (.andI q (.andI (cutDepth_le A m) (.andI t s))))

theorem moment_mean_of_mixed (i : PTm n)
    (data : Γ ⊢[PRAAx] cutComparison G A T S e c P Q m N) :
    Γ ⊢[PRAAx] moment A (matMul e P m m m) m i ≐ moment A (matMul e Q m m m) m i := by
  ipra_obtain ⟨h,p,q,b,t,s⟩ := data
  ipra_obtain ⟨gs,gp,ha,_⟩ := h
  exact moment_eq_of_cutTrace i gs gp ha
    (compare_cutTrace h p q b t s (cutMark_image h p))
    (compare_cutTrace h p q b t s (cutMark_image h q))

theorem trace_mean_of_mixed (data : Γ ⊢[PRAAx] cutComparison G A T S e c P Q m N) :
    Γ ⊢[PRAAx] matTrace (matMul (matMul e P m m m) A m m m) m ≐
      matTrace (matMul (matMul e Q m m m) A m m m) m := by
  ipra_obtain ⟨h,p,q,b,t,s⟩ := data
  ipra_obtain ⟨gs,gp,ha,_⟩ := h
  exact trace_eq_of_cutTrace gs gp ha
    (compare_cutTrace h p q b t s (cutMark_image h p))
    (compare_cutTrace h p q b t s (cutMark_image h q))

theorem mass_of_mixed (data : Γ ⊢[PRAAx] cutComparison G A T S e c P Q m N) :
    Γ ⊢[PRAAx] matTrace (matMul e P m m m) m ≐ matTrace (matMul e Q m m m) m := by
  have z (U : PTm n) : Γ ⊢[PRAAx] moment A U m zero ≐ matTrace U m := by
    unfold moment
    ipra_rw [power_zero] using [RationalMatrixTraceAndProjectors.subst_matTrace,subst_matMul]
    exact matTrace_congr_matEq (matMul_id_right _ _ _)
  exact ipra_chain [← z _, moment_mean_of_mixed zero data, z _]

theorem projected_traces_of_mixed (k : PTm n)
    (data : Γ ⊢[PRAAx] cutComparison G A T S e c P Q m N) :
    Γ ⊢[PRAAx] sameProjectedTraces A (matMul e P m m m) m A (matMul e Q m m m) m k := by
  unfold sameProjectedTraces
  ipra_enter [hi] with [data] using
    [subst_rationalEq,subst_projectedTrace,subst_matMul,subst_cutComparison]
  ipra_scope i sh Δ
  exact rationalEq_of_eq (ipra_chain [matTrace_mul_cyclic _ _ _ _,
    moment_mean_of_mixed (succ i) data, matTrace_mul_cyclic _ _ _ _])

#print axioms cutComparison_of_mixed
#print axioms moment_mean_of_mixed
#print axioms trace_mean_of_mixed
#print axioms mass_of_mixed
#print axioms projected_traces_of_mixed

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
