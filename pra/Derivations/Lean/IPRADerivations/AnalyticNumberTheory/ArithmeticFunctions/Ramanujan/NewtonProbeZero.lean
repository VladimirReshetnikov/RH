import IPRADerivations.Algebra.FiniteAlgebra.CyclicWeightedDilation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonCorrelation

/-! # A weighted probe annihilates the projected Newton vector

The projected factor T absorbs the projector on each unit summand.
The translated weight vanishes on every other summand, so the probe
coordinate equals the full translated correlation sum. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open CyclicBinomial (coord)
open CyclicRing (ofVector of_eq of_times reduce subst_reduce times subst_times)
open CyclicWeightedDilation (probe probe_coord body body_unit body_zero subst_payload)
open NewtonUnitMatrix (tests subst_tests)
open Ramanujan (rationalProjector subst_rationalProjector)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_zero_left)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalResidueCorrelation (translatedBody translated_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m t x T : PTm n} {f : PTm 2}

theorem probe_pairing (t : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (h : Γ ⊢[PRAAx] tests f N m x)
    (fixed : ofVector Γ N (rationalProjector N) * ofVector Γ N T = ofVector Γ N T) :
    Γ ⊢[PRAAx] coord N (probe N T f t x) (projected N m) zero ≐
      sum (translatedBody f) N (testData N m T x t) := by
  have hf : Γ ⊢[PRAAx] reduce N (times N (rationalProjector N) T) ≐ reduce N T :=
    (of_eq Γ N).mp ((of_times Γ N _ _).trans fixed)
  refine (probe_coord T f t x (projected N m) (le_trans Common.one_le_two hn)).eqTrans
    (rational_sum_congr_bounded (body f) (translatedBody f) N _ _ ?_)
  ipra_bind u _hu with [hn,h,hf] shifting [N,m,T,x,t] using
    [subst_payload,subst_projected,subst_testData,subst_tests,subst_reduce,subst_times,
      subst_rationalProjector]
  ipra_cases eq_or_ne (gcd u N') one as [unit,off] with [hn,h,hf]
  · refine (body_unit T' f t' x' (projected N' m') hn unit).eqTrans
      (pairing_at f m' x' t' hn unit (T := T') ?_).eqSymm
    exact (of_times _ N' (rationalProjector N') T').symm.trans ((of_eq _ N').mpr hf)
  · have hp := le_trans Common.one_le_two hn
    have hz := translated_off_unit t' hp h off
    refine (body_zero T' f t' x' (projected N' m') hp hz).eqTrans (Prf.eqSymm ?_)
    exact ipra_chain [translated_at f N' (cyclicConjugate N' T') (vector N' m') x' t' u,
      multiply_congr hz (.eqRefl _),multiply_zero_left _]

theorem probe_zero (hn : Γ ⊢[PRAAx] le two N) (ht : Γ ⊢[PRAAx] gcd t N ≐ one)
    (h : Γ ⊢[PRAAx] tests f N m x)
    (fixed : ofVector Γ N (rationalProjector N) * ofVector Γ N T = ofVector Γ N T) :
    Γ ⊢[PRAAx] coord N (probe N T f t x) (projected N m) zero ≐ scalarZero :=
  (probe_pairing t hn h fixed).eqTrans (pairing_zero T hn ht h)

#print axioms probe_pairing
#print axioms probe_zero

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
