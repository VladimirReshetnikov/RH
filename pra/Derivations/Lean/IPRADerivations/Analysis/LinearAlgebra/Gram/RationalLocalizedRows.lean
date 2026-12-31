import IPRADerivations.Core.GuardedEquivalence
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGlobalIdealRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalizedEntries

/-! # The two level conditions in every localization

At a prime ideal containing A every entry of the difference from
identity belongs to the localized prime ideal. For C only entries
in the last row are tested. -/

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalDoubleCoset (changeAt subst_changeAt integralThrough subst_integralThrough change_integral)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralRepresentation (orderData subst_orderData)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub integralRect_matSub)
open RationalMatrixValuation (localizedEntries subst_localizedEntries idealEntries_iff_localized)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localizedRowsAt (L : PTm 2) (E a U h A C d γ t u p : PTm n) :=
  let m := U*h
  let z := changeAt L p m d γ t u
  let R := lastBlock U h
  localizedEntries p E a h A (matSub z (identityMat m) m m) U U ⋏
    localizedEntries p E a h C (matSub (matMul R z h m m) R h m) one U

def localizedRows (L : PTm 2) (E a U h A C d γ t u : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.all (prime (var 0) ⟶
    localizedRowsAt L (s E) (s a) (s U) (s h) (s A) (s C) (s d) (s γ) (s t) (s u) (var 0))

ipra_subst localizedRowsAt [subst_localizedEntries,subst_changeAt,subst_identityMat,subst_matSub,
  subst_matMul,subst_lastBlock]
ipra_subst localizedRows [subst_prime,subst_localizedRowsAt]

variable {L : PTm 2} {p E a U h A C d γ t u b : PTm n}

theorem localRows_iff_localized (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h b) (hu : Γ ⊢[PRAAx] le one U)
    (iz : Γ ⊢[PRAAx] integralRect p (changeAt L p (U*h) d γ t u) (U*h) (U*h)) :
    Γ ⊢[PRAAx] Fm.iff (localRows L E a U h A C d γ t u p)
      (localizedRowsAt L E a U h A C d γ t u p) := by
  have row := integral_of_integer hp (last_integer h hu)
  refine .iffAnd (idealEntries_iff_localized hp ord
    (integralRect_matSub hp iz (integralRect_identityMat _ _ hp))) (idealEntries_iff_localized hp ord ?_)
  ipra_rw [one_mul h] using [subst_integralRect]
  exact integralRect_matSub hp (integralRect_matMul _ _ _ _ _ _ hp row iz) row

theorem globalRows_iff_localized (ord : Γ ⊢[PRAAx] orderData E a h b) (hu : Γ ⊢[PRAAx] le one U)
    (f : Γ ⊢[PRAAx] integralThrough L (U*h) d γ t u (d+succ γ)) :
    Γ ⊢[PRAAx] Fm.iff (globalRows L E a U h A C d γ t u)
      (localizedRows L E a U h A C d γ t u) := by
  unfold globalRows localizedRows
  refine .iffAll (.iffImpUnder ?_)
  ipra_step [hp] with [ord,hu,f] using [subst_orderData,subst_integralThrough,
    subst_localRows,subst_localizedRowsAt]
  exact localRows_iff_localized hp ord hu (change_integral f hp)

#print axioms subst_localizedRows
#print axioms localRows_iff_localized
#print axioms globalRows_iff_localized

end LeanProofs.IPRA.Analysis.RationalNormRows
