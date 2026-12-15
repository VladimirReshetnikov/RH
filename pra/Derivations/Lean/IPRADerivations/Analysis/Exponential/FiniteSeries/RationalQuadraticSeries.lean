import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticExponential
import IPRADerivations.Foundations.SequencePrefix
import IPRADerivations.Core.LogicTactics

/-! # Finite rational tables for the quadratic exponential correction

Changing the derivatives above order m leaves the coefficient at m
unchanged, even when the two tables have different lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalQuadraticExponential

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at)
open LogarithmExponentialCoefficients (subst_value)
open RationalIntegerNormalization (subst_normalize)
open RationalArithmetic (subst_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_prefix (p m A B h : PTm n) (rows : Γ ⊢[PRAAx] sameThrough A B m) :
    Γ ⊢[PRAAx] coefficient p m A h ≐ coefficient p m B h := by
  refine RationalFiniteSum.sum_ext _ _ _ _ _ ?_
  ipra_enter [_hj] with [rows] using [subst_sameThrough,quo]
  ipra_scope j sh Δ shifting [p,m,A,B,h]
  have r : Δ ⊢[PRAAx] entry A' (monus m' (j+j)) ≐ entry B' (monus m' (j+j)) :=
    same_through_at rows (Common.monus_le_self m' (j+j))
  have e : Δ ⊢[PRAAx] summand p' m' A' h' j ≐ summand p' m' B' h' j := by
    dsimp only [summand]
    ipra_rw [r] using [subst_multiply,subst_normalize,subst_value]
  exact RationalArgmin.rationalEq_congr
    ((body_at _ _ _ _ _).eqTrans e).eqSymm (body_at _ _ _ _ _).eqSymm (.eqRefl _)

def seriesBody : PTm 2 :=
  coefficient (fstT (var 1)) (var 0) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def series (p d A h : PTm n) := sequence seriesBody (succ d) (pairT p (pairT A h))
ipra_subst series [subst_sequence]

theorem series_at (p d A h m : PTm n) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] entry (series p d A h) m ≐ coefficient p m A h := by
  refine (sequence_decode seriesBody (Common.lt_succ_of_le hm)).eqTrans ?_
  ipra_eval [seriesBody,subst_coefficient]

#print axioms coefficient_prefix
#print axioms series_at

end LeanProofs.IPRA.Analysis.RationalQuadraticExponential
