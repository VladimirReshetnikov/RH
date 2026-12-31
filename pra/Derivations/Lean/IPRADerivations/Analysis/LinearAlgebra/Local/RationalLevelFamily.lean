import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitColumnCongruence

/-! # Congruence at a finite level in a regular representation

A family F receives a prime and a row parameter. The congruences
for level K use the exponent of p in K, including exponent zero
for primes through K which do not divide it. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalLevelFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat)
open RationalIntegralBlocks (integerBasis subst_integerBasis)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def regular (F : PTm 2) (E a u v h K x : PTm n) :=
  let t := fun r : PTm n => Syn.shift r
  let A := inst2 F (var 0) (t x)
  Fm.all (le (var 0) (t K) ⟶ prime (var 0) ⟶
    isBlockAlgMat (t E) (t a) (t u) (t v) (t h) A ⋏ integralRect (var 0) A (t u*t h) (t v*t h))

ipra_subst regular [subst_prime,subst_isBlockAlgMat,subst_integralRect,subst_inst2]

def congruent (F : PTm 2) (r s K x y : PTm n) :=
  let t := fun z : PTm n => Syn.shift z
  Fm.all (le (var 0) (t K) ⟶ prime (var 0) ⟶ modAt (var 0) (val (var 0) (t K))
    (inst2 F (var 0) (t x)) (inst2 F (var 0) (t y)) (t r) (t s))

ipra_subst congruent [subst_prime,subst_modAt,subst_inst2,subst_val]

def col (F : PTm 2) (p u v h x j : PTm n) :=
  matMul (inst2 F p x) (stdCol (v*h) (j*h)) (u*h) (v*h) one

ipra_subst col [subst_matMul,subst_inst2,subst_stdCol]

def colArgs (u v h x j : PTm n) := pairT u (pairT v (pairT h (pairT x j)))

ipra_subst colArgs [subst_pairT]

def colProgram (F : PTm 2) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 4 (var 1)))
    (col F (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)

theorem col_program_at (F : PTm 2) (p u v h x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (colProgram F) p (colArgs u v h x j) ≐ col F p u v h x j := by
  refine (subst_pairVector_eq (k := 4) (col F (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))
    p ![u,v,h,x,j]).eqTrans ?_
  rw [subst_col]
  exact .eqRefl _

variable {F : PTm 2} {p E a u v h r s K x y j : PTm n}

theorem regular_at (f : Γ ⊢[PRAAx] regular F E a u v h K x)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le p K) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u v h (inst2 F p x) ⋏ integralRect p (inst2 F p x) (u*h) (v*h) := by
  ipra_elim f at p with [hk,hp] using [regular,subst_prime,subst_isBlockAlgMat,
    subst_integralRect,subst_inst2]

theorem congruent_at (c : Γ ⊢[PRAAx] congruent F r s K x y)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le p K) :
    Γ ⊢[PRAAx] modAt p (val p K) (inst2 F p x) (inst2 F p y) r s := by
  ipra_elim c at p with [hk,hp] using [congruent,subst_prime,subst_modAt,subst_val,subst_inst2]

theorem congruent_col (hh : Γ ⊢[PRAAx] le one h)
    (c : Γ ⊢[PRAAx] congruent F (u*h) (v*h) K x y) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] congruent (colProgram F) (u*h) one K (colArgs u v h x j) (colArgs u v h y j) := by
  unfold congruent
  ipra_enter [hk,hp] with [hh,c,hj] using [subst_congruent,subst_prime,subst_modAt,subst_val,
    subst_inst2,subst_colArgs]
  ipra_scope p _ _ shifting [u,v,h,x,y,j]
  ipra_rw [col_program_at F p u' v' h' x' j',col_program_at F p u' v' h' y' j']
    using [subst_modAt,subst_inst2]
  exact unitColumnsAt_at (unitColumnsAt_of_modAt hp hh (congruent_at c hp hk)) hj

def sameColumns (F : PTm 2) (u v h K x y : PTm n) :=
  let t := fun z : PTm n => Syn.shift z
  let args := fun z => colArgs (t u) (t v) (t h) (t z) (var 0)
  Fm.all (lt (var 0) (t v) ⟶ congruent (colProgram F) (t u*t h) one (t K) (args x) (args y))

ipra_subst sameColumns [subst_congruent,subst_colArgs]

theorem same_columns_at (c : Γ ⊢[PRAAx] sameColumns F u v h K x y)
    (hj : Γ ⊢[PRAAx] lt j v) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le p K) :
    Γ ⊢[PRAAx] modAt p (val p K) (col F p u v h x j) (col F p u v h y j) (u*h) one := by
  have z : Γ ⊢[PRAAx] congruent (colProgram F) (u*h) one K (colArgs u v h x j) (colArgs u v h y j) := by
    ipra_elim c at j with [hj] using [sameColumns,subst_congruent,subst_colArgs]
  have m := congruent_at z hp hk
  ipra_rw [col_program_at F p u v h x j,col_program_at F p u v h y j] at m
    using [subst_modAt,subst_inst2]
  exact m

theorem congruent_of_columns (basis : Γ ⊢[PRAAx] integerBasis E h)
    (hh : Γ ⊢[PRAAx] le one h) (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (l : Γ ⊢[PRAAx] regular F E a u v h K x) (r : Γ ⊢[PRAAx] regular F E a u v h K y)
    (c : Γ ⊢[PRAAx] sameColumns F u v h K x y) :
    Γ ⊢[PRAAx] congruent F (u*h) (v*h) K x y := by
  unfold congruent
  ipra_enter [hk,hp] with [basis,hh,unit,l,r,c] using [subst_prime,subst_integerBasis,subst_matEq,
    subst_stdCol,subst_regular,subst_sameColumns,subst_modAt,subst_val,subst_inst2]
  refine modAt_of_unitColumnsAt hp basis hh unit (regular_at l hp hk).andE₁
    (regular_at r hp hk).andE₁ ?_
  unfold unitColumnsAt
  ipra_enter [hj] with [hp,hk,c] using [subst_prime,subst_sameColumns,subst_modAt,subst_val,
    subst_inst2,subst_matMul,subst_stdCol]
  exact same_columns_at c hj hp hk

#print axioms col_program_at
#print axioms regular_at
#print axioms congruent_at
#print axioms congruent_col
#print axioms same_columns_at
#print axioms congruent_of_columns

end LeanProofs.IPRA.Analysis.RationalLevelFamily
