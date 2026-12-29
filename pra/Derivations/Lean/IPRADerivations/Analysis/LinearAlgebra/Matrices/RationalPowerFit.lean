import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedTraceTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutatorMoments

/-! # Projection onto a finite list of powers

One list begins at the identity and the other at the first positive
power. A self-adjoint generator yields a self-adjoint fit matching
all requested trace moments, including for a nonsymmetric input. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalPowerFit

open_ipra
open RationalCyclicAction (power subst_power commutes subst_commutes commute_power)
open RationalEqualizerTrace (sameMoments moment subst_moment)
open RationalMatrixAlgebra
open RationalMatrixFamilies (project subst_project project_commutes project_selfAdjoint project_agrees)
open RationalMatrixTraceAndProjectors (subst_matTrace)
open RationalMetricTraceInequalities (selfAdjoint subst_selfAdjoint selfAdjoint_power selfAdjointFamily)
open RationalOperatorColumns (traceAgreement subst_traceAgreement traceAgreement_at)
open RationalProjectedEnergy (preserves)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A X Y m N i : PTm n}

def degree (pos : Bool) (i : PTm n) := if pos then succ i else i

def powers (pos : Bool) : PTm 2 :=
  power (fstT (var 1)) (sndT (var 1)) (degree pos (var 0))

theorem powers_at (pos : Bool) (A m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (powers pos) i (pairT A m) ≐ power A m (degree pos i) := by
  cases pos <;> ipra_eval! [powers,degree,subst_power]

theorem positive_at (A m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (powers true) i (pairT A m) ≐ power A m (succ i) :=
  powers_at true A m i

theorem initial_at (A m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (powers false) i (pairT A m) ≐ power A m i :=
  powers_at false A m i

def fit (pos : Bool) (G A X m N : PTm n) := project (powers pos) G X m N (pairT A m)

ipra_subst fit [subst_project,subst_pairT]

theorem family (pos : Bool) (N : PTm n) (h : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] selfAdjointFamily (powers pos) G N m (pairT A m) := by
  unfold selfAdjointFamily
  ipra_enter [_hi] with [h] using [subst_selfAdjoint,subst_inst2,subst_pairT]
  ipra_rw [powers_at] using [subst_selfAdjoint]
  exact selfAdjoint_power _ h

theorem centralizes (pos : Bool) (N : PTm n) (h : Γ ⊢[PRAAx] commutes Y A m) :
    Γ ⊢[PRAAx] preserves (powers pos) Y N m (pairT A m) := by
  unfold preserves
  ipra_enter [_hi] with [h] using [subst_matEq,subst_matMul,subst_commutes,subst_inst2,subst_pairT]
  ipra_rw [powers_at] using [subst_matEq,subst_matMul]
  exact commute_power _ h

theorem fit_selfAdjoint (pos : Bool) (X N : PTm n) (h : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] selfAdjoint G (fit pos G A X m N) m :=
  project_selfAdjoint X (family pos N h)

theorem fit_commutes (pos : Bool) (G X N : PTm n) (h : Γ ⊢[PRAAx] commutes Y A m) :
    Γ ⊢[PRAAx] commutes Y (fit pos G A X m N) m :=
  project_commutes G X (centralizes pos N h)

theorem fit_agrees (pos : Bool) (X N : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] traceAgreement (powers pos) (fit pos G A X m N) X m N (pairT A m) :=
  project_agrees X gs gp (family pos N h)

theorem positive_moment_at
    (h : Γ ⊢[PRAAx] traceAgreement (powers true) X Y m N (pairT A m))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] moment A X m (succ i) ≐ moment A Y m (succ i) := by
  have t := traceAgreement_at h hi
  ipra_rw [positive_at] at t using [subst_matTrace,subst_matMul]
  exact t

theorem initial_moment_at
    (h : Γ ⊢[PRAAx] traceAgreement (powers false) X Y m N (pairT A m))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] moment A X m i ≐ moment A Y m i := by
  have t := traceAgreement_at h hi
  ipra_rw [initial_at] at t using [subst_matTrace,subst_matMul]
  exact t

theorem fit_moments (X N : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] sameMoments A (fit false G A X m N) X m N := by
  have v := fit_agrees false X N gs gp h
  unfold sameMoments
  ipra_enter [hi] with [v] using [subst_traceAgreement,subst_moment,subst_fit,subst_pairT]
  have e := initial_moment_at v hi
  exact e

#print axioms powers_at
#print axioms fit_selfAdjoint
#print axioms fit_commutes
#print axioms fit_agrees
#print axioms fit_moments

end LeanProofs.IPRA.Analysis.RationalPowerFit
