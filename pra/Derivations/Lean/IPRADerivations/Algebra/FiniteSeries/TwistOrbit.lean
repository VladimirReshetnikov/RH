import IPRADerivations.Algebra.FiniteSeries.WordTwist
import IPRADerivations.Foundations.Iteration

/-! # Iterate a twist and accumulate its correction factors

The second program starts from the unit. At a successor it applies
the same twist and then multiplies by the fixed correction W. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.TraceInvariant (run run_zero run_succ)
open LeanProofs.IPRA.Foundations.Iteration (subst_run orbit orbit_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def twistBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let u := sndT (sndT (var 1))
  wordTwist (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT u) (sndT u) (var 0)

theorem twist_body_at (q F R S d L z s A : PTm n) :
    Γ ⊢[PRAAx] inst2 twistBody A (tripleData q F R S d L z s) ≐ wordTwist q F R S d L z s A := by
  ipra_eval [twistBody,tripleData,subst_wordTwist]

def twistStep : PTm 2 :=
  let x := fstT (var 1)
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (sndT x)
  let u := sndT (sndT x)
  let T := wordTwist (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT u) (sndT u)
  jetMul (fstT a) (sndT a) (fstT b) (sndT b) (wordLength (fstT c) (sndT c)) (T (var 0)) (sndT (var 1))

theorem twist_step_at (q F R S d L z s W C : PTm n) :
    Γ ⊢[PRAAx] inst2 twistStep C (pairT (tripleData q F R S d L z s) W) ≐
      jetMul q F R S (wordLength d L) (wordTwist q F R S d L z s C) W := by
  ipra_eval [twistStep,tripleData,subst_wordTwist,subst_wordLength,subst_jetMul]

def twistOrbit (q F R S d L z s A i : PTm n) :=
  run twistBody i A (tripleData q F R S d L z s)
omit [Coefficients] in
ipra_subst twistOrbit [subst_run,subst_tripleData]

def twistFactors (q F R S d L z s W i : PTm n) :=
  run twistStep i (jetUnit q F R S (wordLength d L)) (pairT (tripleData q F R S d L z s) W)
omit [Coefficients] in
ipra_subst twistFactors [subst_run,subst_tripleData,subst_jetUnit,subst_wordLength]

theorem twist_orbit_succ (q F R S d L z s A i : PTm n) :
    Γ ⊢[PRAAx] twistOrbit q F R S d L z s A (succ i) ≐
      wordTwist q F R S d L z s (twistOrbit q F R S d L z s A i) :=
  (run_succ _ _ _ _).eqTrans (twist_body_at _ _ _ _ _ _ _ _ _)

theorem twist_factors_succ (q F R S d L z s W i : PTm n) :
    Γ ⊢[PRAAx] twistFactors q F R S d L z s W (succ i) ≐
      jetMul q F R S (wordLength d L) (wordTwist q F R S d L z s (twistFactors q F R S d L z s W i)) W :=
  (run_succ _ _ _ _).eqTrans (twist_step_at _ _ _ _ _ _ _ _ _ _)

def twistNorm (q F R S d L z s A m : PTm n) :=
  jetProduct (orbit twistBody) q F R S (wordLength d L) m (pairT A (tripleData q F R S d L z s))
omit [Coefficients] in
ipra_subst twistNorm [subst_jetProduct,subst_wordLength,subst_tripleData]

#print axioms twist_body_at
#print axioms twist_step_at
#print axioms twist_orbit_succ
#print axioms twist_factors_succ

end LeanProofs.IPRA.Algebra.FiniteSeries
