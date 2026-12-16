import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedDiscard
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalMeanPairing

/-! # Weighted traces controlled by the squared mass of the permutation mean -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matSub subst_matSub subst_matTrace matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMetricTraceInequalities (orthProjector subst_orthProjector selfAdjoint subst_selfAdjoint
  selfAdjoint_id rectMetricAdjoint subst_rectMetricAdjoint matrix_greedy_energy_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMetricTraceInequalities (selfAdjoint_mul_adjoint_left rectMetricAdjoint_mul
  hsNormSq_congr_matEq hsNormSq_left_projector_le)
open RationalMatrixTraceAndProjectors (metricAdjoint_eq_of_self_adjoint)
open RationalMetricTraceInequalities (orthProjector_complement)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)open RationalMatrixAverages (weighted weightedTrace weightedDefect weighted_trace weighted_compression
  trace_at)
open RationalAlgebra (multiply_congr)
open RationalSignedPairing (dot dot_at invariant squares mean meanData mean_bound)
open RationalFiniteSum (termwiseEq sum_ext subst_term)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open GaussianRationalSyntheticBounds (natCode_congr)

def character (B : PTm 2) : PTm 2 :=
  matTrace (inst2 B (var 0) (fstT (var 1))) (sndT (var 1))

theorem character_at (B : PTm 2) (i y s : PTm n) :
    Γ ⊢[PRAAx] inst2 (character B) i (pairT y s) ≐ matTrace (inst2 B i y) s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT y s] (character B) ≐ _
  simp only [character,subst_matTrace,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_matTrace,subst_inst2]

theorem trace_dot (c B : PTm 2) (N w y s : PTm n) :
    Γ ⊢[PRAAx] weightedTrace c B N w y s ≐ dot c (character B) N w (pairT y s) := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] using [subst_rationalEq,subst_term,subst_pairT,RationalMatrixAverages.subst_data]
  apply rationalEq_of_eq
  refine (trace_at _ _ _ _ _ _).eqTrans ?_
  exact (multiply_congr (.eqRefl _) (character_at _ _ _ _).eqSymm).eqTrans (dot_at _ _ _ _ _).eqSymm

theorem trace_from_mean (B : PTm 2) {p q c : PTm 2} {N K w y z b s : PTm n}
    (hK : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] invariant p q c N K w z)
    (small : Γ ⊢[PRAAx] rationalLE (multiply (natCode (two*pw b (num 8))) (squares c N w)) (natCode one))
    (large : Γ ⊢[PRAAx] rationalLE (squares (mean p (character B)) N (meanData K z (pairT y s)))
      (natCode (two*(s*s)))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 4))) (weightedTrace c B N w y s)) (natCode s) := by
  have e : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ num 4 + num 4 := by
    apply deriveNat; ipra_simps; norm_num
  have sq := (congrAp2 powF e (.eqRefl b)).eqTrans (pw_add b (num 4) (num 4))
  refine rationalLE_congr (multiply_congr (.eqRefl _) (trace_dot _ _ _ _ _ _).eqSymm) (.eqRefl _) ?_
  exact mean_bound (character B) hK h (by ipra_le!)
    (rationalLE_congr (multiply_congr (natCode_congr (congrMul (.eqRefl _) sq)) (.eqRefl _))
      (.eqRefl _) small) large

#print axioms trace_from_mean

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
