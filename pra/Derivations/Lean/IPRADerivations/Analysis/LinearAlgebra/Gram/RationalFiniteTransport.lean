import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalRepresentative
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAwayIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLocalTransport
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector

/-! # Testing a fixed rational change of representative at finitely many primes

For a candidate γ from u to t, require g(t)⁻¹ γ g(u) to be
integral everywhere and principal at level K. The support bound
and the code of γ give a finite cutoff for integrality. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val subst_val)
open RationalIntegralBlocks (integral_above_equal_code)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt subst_modAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def changeAt (L : PTm 2) (p m D γ t u : PTm n) :=
  transport (point L p D m t) (point L p D m u) γ m

ipra_subst changeAt [subst_transport,subst_point]

def integralThrough (L : PTm 2) (m D γ t u B : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.all (le (var 0) (s B) ⟶ prime (var 0) ⟶
    integralRect (var 0) (changeAt L (var 0) (s m) (s D) (s γ) (s t) (s u)) (s m) (s m))

ipra_subst integralThrough [subst_prime,subst_integralRect,subst_changeAt]

def principalChange (L : PTm 2) (m D K γ t u : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.all (le (var 0) (s K) ⟶ prime (var 0) ⟶ modAt (var 0) (val (var 0) (s K))
    (changeAt L (var 0) (s m) (s D) (s γ) (s t) (s u)) (identityMat (s m)) (s m) (s m))

ipra_subst principalChange [subst_prime,subst_val,subst_modAt,subst_changeAt,subst_identityMat]

def sends (L : PTm 2) (E a H U h D K γ t u : PTm n) :=
  isometry E a H U h γ ⋏ integralThrough L (U*h) D γ t u (D+succ γ) ⋏
    principalChange L (U*h) D K γ t u

ipra_subst sends [subst_isometry,subst_integralThrough,subst_principalChange]

variable {L : PTm 2} {p m D K γ t u B : PTm n}

theorem integral_through_at (f : Γ ⊢[PRAAx] integralThrough L m D γ t u B)
    (hp : Γ ⊢[PRAAx] prime p) (leB : Γ ⊢[PRAAx] le p B) :
    Γ ⊢[PRAAx] integralRect p (changeAt L p m D γ t u) m m := by
  ipra_elim f at p with [leB,hp] using [integralThrough,subst_prime,subst_integralRect,subst_changeAt]

theorem principal_change_at (f : Γ ⊢[PRAAx] principalChange L m D K γ t u)
    (hp : Γ ⊢[PRAAx] prime p) (leK : Γ ⊢[PRAAx] le p K) :
    Γ ⊢[PRAAx] modAt p (val p K) (changeAt L p m D γ t u) (identityMat m) m m := by
  ipra_elim f at p with [leK,hp] using [principalChange,subst_prime,subst_val,subst_modAt,
    subst_changeAt,subst_identityMat]

theorem change_away (L : PTm 2) (γ m t u : PTm n) (gt : Γ ⊢[PRAAx] lt D p) :
    Γ ⊢[PRAAx] matEq (changeAt L p m D γ t u) γ m m := by
  unfold changeAt
  ipra_rw [point_gt L p D m t gt,point_gt L p D m u gt] using [subst_transport,subst_matEq]
  exact transport_identity γ m

theorem change_integral (f : Γ ⊢[PRAAx] integralThrough L m D γ t u (D+succ γ))
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (changeAt L p m D γ t u) m m := by
  ipra_rcases lt_or_le (D+succ γ) p as large | small with [hp,f]
  · exact integral_above_equal_code m m hp (lt_of_le_of_lt (le_add_left _ _) large)
      (wellFormedRect_matMul _ _ m m m) (change_away L γ m t u (lt_of_le_of_lt (le_add_right _ _) large))
  exact integral_through_at f hp small

#print axioms subst_sends
#print axioms integral_through_at
#print axioms principal_change_at
#print axioms change_away
#print axioms change_integral

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
