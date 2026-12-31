import IPRADerivations.Algebra.QuadraticOrder
import IPRADerivations.DiophantineNumberTheory.QuadraticGeneratorProjection

/-! # Multiplicative evaluation at the two roots of X² − X + T

The error in multiplying evaluations is the product of the two
linear coefficients times r² − r + T, the same at r and 1−r.
Conjugation exchanges the evaluations even before reduction. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (correction)
open SignedEuclidean (remainder same_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem evaluation_mul (T Q r : PTm n) (u v : QT n)
    (hq : Γ ⊢[PRAAx] le one Q) (hr : Γ ⊢[PRAAx] rem (r*r+T) Q ≐ rem r Q) :
    let z := QT.mul (-ZT.ofNat T) (ZT.ofNat one) u v
    Γ ⊢[PRAAx] remainder (z.re + ZT.ofNat r * z.im) Q ≐
      remainder ((u.re + ZT.ofNat r * u.im) * (v.re + ZT.ofNat r * v.im)) Q := by
  intro z
  refine same_residue Q _ _ (-(correction Q T r * u.im * v.im)) hq ?_
  ipra_lc [z,QT.mul,correction] -(ZT.toZ Γ u.im * ZT.toZ Γ v.im) *
    natEq (Division.add_mul_eq_of_rem_eq hr)

theorem project_mul (T Q r : PTm n) (u v : QT n)
    (hq : Γ ⊢[PRAAx] le one Q) (hr : Γ ⊢[PRAAx] rem (r*r+T) Q ≐ rem r Q) :
    let z := QT.mul (-ZT.ofNat T) (ZT.ofNat one) u v
    Γ ⊢[PRAAx] remainder (project r z.re z.im) Q ≐
      remainder (project r u.re u.im * project r v.re v.im) Q := by
  intro z
  refine same_residue Q _ _ (-(correction Q T r * u.im * v.im)) hq ?_
  ipra_lc [z,QT.mul,project,correction] -(ZT.toZ Γ u.im * ZT.toZ Γ v.im) *
    natEq (Division.add_mul_eq_of_rem_eq hr)

theorem evaluation_conj (r : PTm n) (u : QT n) :
    let z := QT.conj (ZT.ofNat one) u
    Γ ⊢[PRAAx] ZT.eq (z.re + ZT.ofNat r * z.im) (project r u.re u.im) := by
  intro z
  ipra_lc [z,QT.conj,project]

theorem project_conj (r : PTm n) (u : QT n) :
    let z := QT.conj (ZT.ofNat one) u
    Γ ⊢[PRAAx] ZT.eq (project r z.re z.im) (u.re + ZT.ofNat r * u.im) := by
  intro z
  ipra_lc [z,QT.conj,project]

#print axioms evaluation_mul
#print axioms project_mul
#print axioms evaluation_conj
#print axioms project_conj

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
