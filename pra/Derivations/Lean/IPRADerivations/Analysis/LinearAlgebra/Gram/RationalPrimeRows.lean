import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPrimeDivisorTest
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularChange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularRows

/-! # The level conditions at the primes dividing the two generators

The first generator constrains every entry at its prime ideals.
The second constrains the entries in the last row at its own primes. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDoubleCoset (changeAt subst_changeAt isometricPoint sends change_regular change_integral)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralRepresentation (orderData)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub integralRect_matSub)
open RationalMatrixValuation (idealEntries subst_idealEntries reducedAt)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primeRows (L : PTm 2) (E a p q N U h A C d γ t u : PTm n) :=
  let m := U*h
  let z := fun l => changeAt L l m d γ t u
  let full := fun l => idealEntries l E a h A (matSub (z l) (identityMat m) m m) U U
  let R := lastBlock U h
  full p ⋏ full q ⋏ idealEntries N E a h C (matSub (matMul R (z N) h m m) R h m) one U

ipra_subst primeRows [subst_idealEntries,subst_changeAt,subst_identityMat,subst_matSub,
  subst_matMul,subst_lastBlock]

theorem prime_rows {L : PTm 2} {E a b H U h p q N A B C D d γ t u : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E a h b) (hu : Γ ⊢[PRAAx] le one U)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (ltpq : Γ ⊢[PRAAx] lt p q)
    (rp : Γ ⊢[PRAAx] reducedAt p E h) (rq : Γ ⊢[PRAAx] reducedAt q E h)
    (rn : Γ ⊢[PRAAx] reducedAt N E h)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q)) (cd : Γ ⊢[PRAAx] pair C D h N)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (rb : Γ ⊢[PRAAx] inRegAlg E a h B)
    (rc : Γ ⊢[PRAAx] inRegAlg E a h C) (rd : Γ ⊢[PRAAx] inRegAlg E a h D)
    (l : Γ ⊢[PRAAx] isometricPoint L E a H U h d t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a H U h d u)
    (f : Γ ⊢[PRAAx] sends L E a H U h d zero γ t u) :
    Γ ⊢[PRAAx] Fm.iff (factorRows L p q N U h A C d γ t u)
      (primeRows L E a p q N U h A C d γ t u) := by
  ipra_rcases pair_primes hp hq ltpq ab as ⟨pq,qp,rev⟩
  have alg := ord.andE₁.andE₁
  have reg {v} (hv : Γ ⊢[PRAAx] prime v) :=
    regular_rows alg.andE₁ hu (change_regular hv alg l r f)
  have through := f.andE₂.andE₁
  have full {v} (hv : Γ ⊢[PRAAx] prime v) :=
    integralRect_matSub hv (change_integral through hv) (integralRect_identityMat _ _ hv)
  have row := integral_of_integer hn (last_integer h hu)
  have last := integralRect_matSub hn
    (integralRect_matMul _ _ _ _ _ _ hn row (change_integral through hn)) row
  exact .iffAnd (prime_divisor_test hp pq ord rp ab ra rb (reg hp).andE₁ (full hp))
    (.iffAnd (prime_divisor_test hq qp ord rq rev ra rb (reg hq).andE₁ (full hq))
      (prime_row_test hn ord rn cd rc rd (reg hn).andE₂ last))

#print axioms subst_primeRows
#print axioms prime_rows

end LeanProofs.IPRA.Analysis.RationalNormRows
