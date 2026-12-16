import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalOptimalCarry

/-! # The common column denominator at an integral prime

Every denominator factor is a unit, first within one column and
then in the outer product. The computed scale therefore works
simultaneously at all primes of integrality of the input. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalColumnDenominator

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalFiberVandermonde (table_length)
open RationalLocalOptimalCarry (integralRect_transpose)
open RationalPrimeValuationOrder (not_dvd_one_of_prime)
open RationalMatrixAlgebra
open RationalSupMetric (rowDenominator subst_rowDenominator denominatorBody denominatorBody_at
  commonDenominator denominatorRows denominatorRows_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_product (g : PTm 2) (p m x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      neg (dvd (Syn.shift p) (inst2 g (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] neg (dvd p (ap2 (prodF g) m x)) := by
  ipra_induct_upto m using [dvd]
  · ipra_rw [prod_zero] using [dvd]
    exact not_dvd_one_of_prime hp
  · ipra_step [ih,hi] with [hp] using [subst_prime,dvd]
    have unit := h.allOpen.wk2.impE hi
    ipra_rw [prod_succ] using [dvd]
    exact .impI (.orE (euclid_lemma_at hp.wk .hyp0) (ih.wk.wk.impE .hyp0) (unit.wk.wk.impE .hyp0))

theorem row_unit (p A m k i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (int : Γ ⊢[PRAAx] integralRect p A m k) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] neg (dvd p (rowDenominator (entry A i) k)) := by
  apply unit_product denominatorBody p k (entry A i) hp
  ipra_enter [hj] with [int,hi] using [dvd,subst_integralRect,subst_entry]
  rw [denominatorBody_at]
  exact integralRect_at int hi hj

theorem common_unit (p A k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (int : Γ ⊢[PRAAx] integralRect p A (length A) k) :
    Γ ⊢[PRAAx] neg (dvd p (commonDenominator A k)) := by
  apply unit_product denominatorRows p (length A) (pairT k A) hp
  ipra_enter [hi] with [hp,int] using [dvd,subst_prime,subst_integralRect,subst_length]
  ipra_rw [denominatorRows_at] using [dvd]
  exact row_unit _ _ _ _ _ hp int hi

theorem scale_unit (p Y m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (int : Γ ⊢[PRAAx] integralRect p Y m k) :
    Γ ⊢[PRAAx] neg (dvd p (scale Y m k)) := by
  have len : Γ ⊢[PRAAx] length (transpose Y m k) ≐ k := table_length _ _ _ _
  exact common_unit p _ _ hp (integralRect_congr (.eqRefl _) (.eqRefl _) len.eqSymm (.eqRefl _)
    (integralRect_transpose p Y m k int))

#print axioms scale_unit

end LeanProofs.IPRA.Analysis.RationalColumnDenominator
