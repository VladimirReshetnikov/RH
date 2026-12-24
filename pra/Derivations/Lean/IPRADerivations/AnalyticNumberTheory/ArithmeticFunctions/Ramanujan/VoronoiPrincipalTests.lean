import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrimeProducts
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrimeTest

/-! # Translated Jacobi tests from a common system of labels

The label map, its period, and a distinguished nonzero value are
shared across the entire test. The pair (j,t) indexes a separate
product for each admissible step and each unit translate. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi.ProductLabels

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} (A : ProductLabels) (x : ZB)
variable {q h M j c p k y v w z : PTm n}

def translates (q h M m j v w z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ (gcd (var 0) (Syn.shift M) ≐ one) ⟶
    A.certificate x (Syn.shift q) (Syn.shift h) (Syn.shift M) (Syn.shift m)
      (Syn.shift j) (var 0) (Syn.shift v) (Syn.shift w)
      (pairT (Syn.shift j) (pairT (var 0) (Syn.shift z))))
ipra_subst translates [↓Gcd.subst_gcd,subst_certificate,subst_pairT]

def family (q h M m c v w z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶ neg (dvd (Syn.shift M) (var 0)) ⟶
    neg (dvd (Syn.shift M) (succ (var 0))) ⟶
    A.translates x (Syn.shift q) (Syn.shift h) (Syn.shift M) (Syn.shift m)
      (var 0) (Syn.shift v) (Syn.shift w) (Syn.shift z))
ipra_subst family [dvd,rem,subst_ap2,subst_translates]

theorem row_zeros (hp : Γ ⊢[PRAAx] prime p) (hy : Γ ⊢[PRAAx] dvd (pw p k) y)
    (cal : Γ ⊢[PRAAx] A.calibration (pw p (succ k)) y w)
    (rows : Γ ⊢[PRAAx] A.translates x q h M (pw p (succ k)) j v w z) :
    Γ ⊢[PRAAx] primeRowZeros x q h M (pw p (succ k)) j v := by
  have allRows := rows.allOpen
  simp only [Syn.shift,pw,subst_ap2,ConciseIPRA.PTm.subst_succ] at allRows
  unfold primeRowZeros
  ipra_enter [ht,ut] with [hp,hy,cal] using
    [Fermat.subst_prime,subst_calibration,↓Gcd.subst_gcd,dvd,rem,pw,subst_ap2]
  exact A.row_multiple x hp hy cal ((allRows.wk2.impE ht).impE ut)

theorem prime_zeros (hp : Γ ⊢[PRAAx] prime p) (hy : Γ ⊢[PRAAx] dvd (pw p k) y)
    (cal : Γ ⊢[PRAAx] A.calibration (pw p (succ k)) y w)
    (rows : Γ ⊢[PRAAx] A.family x q h M (pw p (succ k)) c v w z) :
    Γ ⊢[PRAAx] primeZeros x q h M (pw p (succ k)) c v := by
  have allRows := rows.allOpen
  simp only [Syn.shift,pw,subst_ap2,ConciseIPRA.PTm.subst_succ] at allRows
  unfold primeZeros
  ipra_enter [hj,a,b] with [hp,hy,cal] using
    [Fermat.subst_prime,subst_calibration,dvd,rem,pw,subst_ap2]
  exact A.row_zeros x hp hy cal (((allRows.wk3.impE hj).impE a).impE b)

#print axioms subst_translates
#print axioms subst_family
#print axioms row_zeros
#print axioms prime_zeros

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi.ProductLabels
