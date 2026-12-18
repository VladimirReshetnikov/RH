import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralLattice

/-! # An invariant local lattice for a periodic rational matrix

Take the row lattice of the first N powers, including the identity.
Right multiplication by U preserves it when U^N = I. Applying the
local row basis algorithm gives an explicit integral conjugate.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalFullRankSolver (fullColumns leftInverse)
open RationalKroneckerProduct (lt_factor_right kron_quo_lt)
open RationalLocalDefect (integralRect_subMat)
open RationalLocalLattice (rowBasis subst_rowBasis row_basis_full row_basis_inverse_integral
  row_basis_integral conjugate subst_conjugate integralInLattice lattice_of_conjugate)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U Y N m r : PTm n}

theorem integral_of_powerRows (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p (matMul (powerRows U m N) Y (N*m) m m) (N*m) m)
    (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] integralRect p (matMul (power U m r) Y m m m) m m :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_symm (product_block U Y m hr))
    (integralRect_subMat _ _ _ _ _ _ _ _ (block_bound m hr)
      (le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl m)) h)

theorem shifted_block_integral (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p (matMul (powerRows U m N) Y (N*m) m m) (N*m) m)
    (last : Γ ⊢[PRAAx] integralRect p (matMul (power U m N) Y m m m) m m)
    (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] integralRect p (matMul (power U m r) (matMul U Y m m m) m m m) m m := by
  have c := flip (commute_power (Γ := Γ) (A := U) (T := U) (m := m) r (matEq_refl _ _ _))
  have eq := matEq_trans c (matEq_of_eq (power_succ U m r).eqSymm)
  refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left Y m m m eq)) ?_
  ipra_cases (lt_or_eq_of_le hr) as [ltN,eqN] with [hp,h,last]
  · exact integral_of_powerRows hp h ltN
  · ipra_rw [eqN] using [subst_integralRect,subst_matMul,subst_power]
    exact last

theorem powerRows_stable (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p (matMul (powerRows U m N) Y (N*m) m m) (N*m) m)
    (last : Γ ⊢[PRAAx] integralRect p (matMul (power U m N) Y m m m) m m) :
    Γ ⊢[PRAAx] integralRect p (matMul (powerRows U m N) (matMul U Y m m m) (N*m) m m) (N*m) m := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,h,last] using [subst_prime,subst_integral,subst_cell,
    subst_integralRect,subst_matMul,subst_powerRows,subst_power]
  ipra_scope [i,j] sh Δ shifting [U,Y,N,m]
  have block := shifted_block_integral hp h last (kron_quo_lt hi)
  have r := (div_mod_at (x := i) (lt_factor_right hi)).andE₂
  have eq := product_at U' (matMul U' Y' m' m' m') hi hj
  exact integral_of_rationalEq hp (wellFormedRect_at (wellFormedRect_matMul _ _ _ _ _) hi hj)
    eq (integralRect_at block r hj)

def periodBasis (p U m N : PTm n) := rowBasis p (powerRows U m N) (N*m) m
def periodOperator (p U m N : PTm n) := conjugate (periodBasis p U m N) U m

ipra_subst periodBasis [subst_rowBasis,subst_powerRows]
ipra_subst periodOperator [subst_periodBasis,subst_conjugate]

theorem periodBasis_full (U m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] fullColumns (periodBasis p U m N) m m :=
  row_basis_full hp (powerRows_full U m hn)

theorem periodOperator_integral (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] le one N)
    (per : Γ ⊢[PRAAx] matEq (power U m N) (identityMat m) m m) :
    Γ ⊢[PRAAx] integralRect p (periodOperator p U m N) m m := by
  let B := periodBasis p U m N
  let Y := leftInverse B m m
  have rank := powerRows_full U m hn
  have h := row_basis_inverse_integral hp rank
  have eq := matEq_trans per (matEq_of_eq (power_zero U m).eqSymm)
  have last := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_left Y m m m eq) (integral_of_powerRows hp h (r := zero) hn)
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_assoc B U Y m m m m)
    (row_basis_integral hp rank (powerRows_stable hp h last))

theorem lattice_of_period (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] le one N)
    (per : Γ ⊢[PRAAx] matEq (power U m N) (identityMat m) m m) :
    Γ ⊢[PRAAx] integralInLattice p U m :=
  lattice_of_conjugate (X := U) (periodBasis_full U m hp hn) (periodOperator_integral hp hn per)

#print axioms powerRows_stable
#print axioms periodOperator_integral
#print axioms lattice_of_period

end LeanProofs.IPRA.Analysis.RationalCyclicAction
