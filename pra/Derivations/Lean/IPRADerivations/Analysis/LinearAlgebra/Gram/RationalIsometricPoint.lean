import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalClassFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportPoints

/-! # Local isometries with finite support

Each class frame supplies a family of isometries through D.
Extending by the identity gives an isometry at every prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalStarAlgebraTraceForm (isCommRatAlg basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def isometricPoint (L : PTm 2) (E a H U h D t : PTm n) :=
  let s := fun z : PTm n => Syn.shift z
  Fm.all (le (var 0) (s D) ⟶ prime (var 0) ⟶
    isometry (s E) (s a) (s H) (s U) (s h) (inst2 L (var 0) (s t)))

ipra_subst isometricPoint [subst_prime,subst_isometry,subst_inst2]

variable {Y L : PTm 2} {E a H C U h p D R x i t : PTm n}

theorem isometric_at (hp : Γ ⊢[PRAAx] prime p) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) :
    Γ ⊢[PRAAx] isometry E a H U h (point L p D (U*h) t) := by
  ipra_rcases lt_or_le D p as large | small with [hp,alg,f]
  · ipra_rw [point_gt L p D (U*h) t large] using [subst_isometry]
    exact identity_isometry H U alg
  ipra_rw [point_le L p D (U*h) t small] using [subst_isometry]
  ipra_elim f at p with [small,hp] using [isometricPoint,subst_prime,subst_isometry,subst_inst2]

theorem valid_point (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) :
    Γ ⊢[PRAAx] validPoint L (U*h) D t := by
  unfold validPoint
  ipra_enter [_le,_hp]
  exact (step_of_all f).andE₁.andE₂

theorem frame_point (f : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x i) :
    Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D (pairT i (payload U h D x)) :=
  .allI (.impI (.impI (step_of_all f.andE₂.andE₁.andE₂.andE₂).andE₁))

#print axioms subst_isometricPoint
#print axioms isometric_at
#print axioms valid_point
#print axioms frame_point

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
