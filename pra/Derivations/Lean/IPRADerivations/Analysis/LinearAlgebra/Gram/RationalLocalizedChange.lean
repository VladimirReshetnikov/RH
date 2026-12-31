import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMaximalTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularChange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalizedBlocks

/-! # Integral changes of frame in every localization

The change of frame is regular whenever the three factors are
isometries. Its entrywise tests in the localizations therefore give
integrality of the entire rational matrix at each rational prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalIntegralRepresentation (orderData subst_orderData)
open RationalMatrixAlgebra
open RationalMatrixValuation (localizedBlocks subst_localizedBlocks
  localizedBlocks_of_integral integral_of_localizedBlocks)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localizedChange (L : PTm 2) (E a U h D γ t u : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.all (prime (var 0) ⟶ localizedBlocks (var 0) (s E) (s a) (s h)
    (changeAt L (var 0) (s (U*h)) (s D) (s γ) (s t) (s u)) (s U) (s U))

ipra_subst localizedChange [subst_prime,subst_localizedBlocks,subst_changeAt]

variable {L : PTm 2} {E a b H U h D γ t u p : PTm n}

theorem localizedChange_at (f : Γ ⊢[PRAAx] localizedChange L E a U h D γ t u)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] localizedBlocks p E a h (changeAt L p (U*h) D γ t u) U U := by
  ipra_elim f at p with [hp] using [localizedChange,subst_prime,subst_localizedBlocks,subst_changeAt]

theorem localizedChange_of_integral (ord : Γ ⊢[PRAAx] orderData E a h b)
    (f : Γ ⊢[PRAAx] integralThrough L (U*h) D γ t u (D+succ γ)) :
    Γ ⊢[PRAAx] localizedChange L E a U h D γ t u := by
  unfold localizedChange
  ipra_enter [hp] with [ord,f] using [subst_prime,subst_localizedBlocks,subst_changeAt,
    subst_orderData,subst_integralThrough]
  exact localizedBlocks_of_integral hp ord (change_integral f hp)

theorem integral_of_localizedChange (ord : Γ ⊢[PRAAx] orderData E a h b)
    (l : Γ ⊢[PRAAx] isometricPoint L E a H U h D t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a H U h D u)
    (iso : Γ ⊢[PRAAx] isometry E a H U h γ)
    (f : Γ ⊢[PRAAx] localizedChange L E a U h D γ t u) :
    Γ ⊢[PRAAx] integralThrough L (U*h) D γ t u (D+succ γ) := by
  unfold integralThrough
  ipra_enter [_le,hp] with [ord,l,r,iso,f] using [subst_prime,subst_integralRect,subst_changeAt,
    subst_orderData,subst_isometricPoint,subst_isometry,subst_localizedChange]
  have alg := ord.andE₁.andE₁
  have c := transport_isometry alg (isometric_at hp alg l) (isometric_at hp alg r) iso
  exact integral_of_localizedBlocks hp ord c.andE₁.andE₁ (wellFormedRect_matMul _ _ _ _ _)
    (localizedChange_at f hp)

theorem sends_iff_localized (ord : Γ ⊢[PRAAx] orderData E a h b)
    (l : Γ ⊢[PRAAx] isometricPoint L E a H U h D t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a H U h D u) :
    Γ ⊢[PRAAx] Fm.iff (sends L E a H U h D zero γ t u)
      (isometry E a H U h γ ⋏ localizedChange L E a U h D γ t u) := by
  refine .iffI ?_ ?_
  · ipra_enter [f] with [ord]
    exact .andI f.andE₁ (localizedChange_of_integral ord f.andE₂.andE₁)
  · ipra_enter [f] with [ord,l,r]
    exact .andI f.andE₁ (.andI (integral_of_localizedChange ord l r f.andE₁ f.andE₂)
      (principal_none L (U*h) D γ t u))

#print axioms subst_localizedChange
#print axioms localizedChange_at
#print axioms sends_iff_localized

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
