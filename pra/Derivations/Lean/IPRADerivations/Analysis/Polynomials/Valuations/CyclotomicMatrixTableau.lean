import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMatrixRows

/-!
# Matrix identities implying the valuation grid

The input is a coefficient list, a tableau of successive quotients F,
and a triangle D of consecutive divided differences. The rows use
ordinary equalities of rational matrices and local denominator tests.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open PrimePowerGauss (denom subst_denom)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCyclotomicLattice (action subst_action)
open RationalMatrixAlgebra
open DividedDifferences (width subst_width)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m h H x y z r i N j : PTm n} {A F D : PTm 2}

def initial (A F : PTm 2) (x y N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    read F (Syn.shift y) zero (var 0) ≐ inst2 A (var 0) (Syn.shift x))
ipra_subst initial [subst_read,subst_inst2,Syn.subst_shift,Syn.shift_subst]

def quotientRow (F D : PTm 2) (p U m H h y z N r : PTm n) :=
  synthetic p U m H h r (read F y r zero) (read D z r zero) (read F y (succ r) zero) ⋏
  integralRect p (read F y (succ r) (pred N)) m m ⋏
  matEq (read F y (succ r) (pred N)) (zeroMat m m) m m ⋏
  Fm.all (lt (succ (var 0)) (Syn.shift N) ⟶
    synthetic (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H) (Syn.shift h) (Syn.shift r)
      (read F (Syn.shift y) (Syn.shift r) (succ (var 0)))
      (read F (Syn.shift y) (succ (Syn.shift r)) (var 0))
      (read F (Syn.shift y) (succ (Syn.shift r)) (succ (var 0))))
ipra_subst quotientRow [subst_synthetic,subst_read,subst_matEq,subst_integralRect,subst_zeroMat,
  Syn.subst_shift,Syn.shift_subst]

def quotients (F D : PTm 2) (p U m H h y z N j : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift j)) ⟶ quotientRow F D (Syn.shift p) (Syn.shift U)
    (Syn.shift m) (Syn.shift H) (Syn.shift h) (Syn.shift y) (Syn.shift z) (Syn.shift N) (var 0))
ipra_subst quotients [subst_quotientRow,Syn.subst_shift,Syn.shift_subst]

def differenceRow (D : PTm 2) (p U m H h z j r : PTm n) :=
  Fm.all (lt (var 0) (width (Syn.shift j) (succ (Syn.shift r))) ⟶
    consecutive (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H) (Syn.shift h)
      (var 0) (succ (Syn.shift r))
      (read D (Syn.shift z) (Syn.shift r) (var 0))
      (read D (Syn.shift z) (Syn.shift r) (succ (var 0)))
      (read D (Syn.shift z) (succ (Syn.shift r)) (var 0)))
ipra_subst differenceRow [subst_width,subst_consecutive,subst_read,Syn.subst_shift,Syn.shift_subst]

def differences (D : PTm 2) (p U m H h z j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift j) ⟶ differenceRow D (Syn.shift p) (Syn.shift U)
    (Syn.shift m) (Syn.shift H) (Syn.shift h) (Syn.shift z) (Syn.shift j) (var 0))
ipra_subst differences [subst_differenceRow,Syn.subst_shift,Syn.shift_subst]

theorem step_of_row (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (hh : Γ ⊢[PRAAx] le h H) (row : Γ ⊢[PRAAx] quotientRow F D p U m H h y z N r) :
    Γ ⊢[PRAAx] NewtonDeflation.step (weights F) (weights F) N
      (pairT r (source p U m H h y)) (pairT (succ r) (source p U m H h y))
      (inst2 (DividedDifferences.firstColumn (values D)) r (data p U m H z)) := by
  refine .andI (remainder_at hp t hh row.andE₁)
    (.andI (terminal_at _ hp t row.andE₂.andE₁ row.andE₂.andE₂.andE₁ h) ?_)
  have next := row.andE₂.andE₂.andE₂
  ipra_enter [hi] with [hp,t,hh] using
    [NewtonDeflation.subst_neighbors,subst_pairT,subst_source,subst_action,subst_prime]
  exact neighbors_at hp t hh (next.allOpen.wk.impE hi)

theorem chain_of_quotients (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (hh : Γ ⊢[PRAAx] le h H) (q : Γ ⊢[PRAAx] quotients F D p U m H h y z N j) :
    Γ ⊢[PRAAx] NewtonDeflation.chain (weights F) (DividedDifferences.firstColumn (values D))
      N (source p U m H h y) (data p U m H z) j := by
  unfold NewtonDeflation.chain
  ipra_enter [hr] with [hp,t,hh] using [NewtonDeflation.subst_step,subst_inst2,subst_pairT,
    subst_source,subst_data,subst_action,subst_prime]
  exact step_of_row hp t hh (q.allOpen.wk.impE hr)

theorem adjacent_of_row (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (hh : Γ ⊢[PRAAx] le h H) (small : Γ ⊢[PRAAx] lt (succ r) (pw p h))
    (row : Γ ⊢[PRAAx] differenceRow D p U m H h z j r) :
    Γ ⊢[PRAAx] DividedDifferences.nextRow (values D) (data p U m H z) j r
      (inst2 PrimePowerGauss.lossBody r (pairT p (denom p h))) := by
  unfold DividedDifferences.nextRow
  ipra_enter [hi] with [hp,t,hh,small] using [DividedDifferences.subst_adjacent,subst_inst2,
    subst_pairT,subst_data,subst_action,subst_prime,subst_denom,subst_width]
  exact adjacent_at hp t hh small (row.allOpen.wk.impE hi)

theorem triangle_of_differences (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (hh : Γ ⊢[PRAAx] le h H) (small : Γ ⊢[PRAAx] lt j (pw p h))
    (q : Γ ⊢[PRAAx] differences D p U m H h z j) :
    Γ ⊢[PRAAx] DividedDifferences.triangle (values D) PrimePowerGauss.lossBody
      (data p U m H z) (pairT p (denom p h)) j := by
  unfold DividedDifferences.triangle
  ipra_enter [hr] with [hp,t,hh,small] using [DividedDifferences.subst_nextRow,subst_inst2,
    subst_pairT,subst_data,subst_action,subst_prime,subst_denom]
  exact adjacent_of_row hp t hh (lt_of_le_of_lt hr small) (q.allOpen.wk.impE hr)

theorem seed_of_initial (p U m H h : PTm n) (a : Γ ⊢[PRAAx] initial A F x y N) :
    Γ ⊢[PRAAx] NewtonDeflation.seed (gaussWeightBody (coefficients A)) (weights F) N
      (pairT (data p U m H x) (pairT one (denom p h))) (source p U m H h y) := by
  unfold NewtonDeflation.seed
  ipra_enter [hi] using [subst_valEq,subst_inst2,subst_data,subst_source,subst_pairT,subst_denom]
  exact initial_at _ _ _ _ _ (a.allOpen.wk.impE hi)

#print axioms chain_of_quotients
#print axioms triangle_of_differences
#print axioms seed_of_initial

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix
