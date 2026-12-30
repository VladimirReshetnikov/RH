import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowProducts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedPrecision

/-! # Prime-power congruences for weighted sums with variable row counts

The weights in row i may have denominator p raised to aᵢ.
Congruences for that row need just aᵢ extra digits. The right
factor of the comparison can be shared between all the rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDivision (subtract_congr rationalEq_of_eq)
open RationalInnerInverse (nextRow_entry)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub_at subst_matSub)
open RationalMatrixValuation (modAt bound boundRow subst_modAt cell_bound leftAt_cleared congrAt)
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p l A B s d i Y k b C x : PTm n}
  {h w a E F : PTm 2}

def rowsAt (p l A B s d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    modAt (Syn.shift p) (Syn.shift l) (nextRow (Syn.shift A) (var 0) (Syn.shift d))
      (nextRow (Syn.shift B) (var 0) (Syn.shift d)) one (Syn.shift d))

ipra_subst rowsAt [Syn.subst_shift,Syn.shift_subst,subst_modAt,subst_nextRow]

theorem rowsAt_at (rows : Γ ⊢[PRAAx] rowsAt p l A B s d) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] modAt p l (nextRow A i d) (nextRow B i d) one d := by
  ipra_elim rows at i with [hi] using [rowsAt,subst_modAt,subst_nextRow]

theorem modAt_of_rows (hp : Γ ⊢[PRAAx] prime p) (rows : Γ ⊢[PRAAx] rowsAt p l A B s d) :
    Γ ⊢[PRAAx] modAt p l A B s d := by
  unfold modAt bound boundRow
  ipra_enter [hi,hj] with [hp,rows] using
    [subst_prime,subst_rowsAt,subst_cell,subst_matSub,subst_atLeast]
  ipra_scope j sh Δ
  have z := zero_lt_succ (Γ := Δ) (zero : PTm (n+2))
  refine floor_of_equal _ _ _ _ hp (rationalEq_of_eq ?_)
    (cell_bound (rowsAt_at rows hi) z hj)
  exact (matSub_at _ _ _ _ _ _ hi hj).eqTrans
    ((subtract_congr (nextRow_entry _ _ hj).eqSymm (nextRow_entry _ _ hj).eqSymm).eqTrans
      (matSub_at _ _ _ _ _ _ z hj).eqSymm)

def modularFactors (p l : PTm n) (h w a E F : PTm 2) (s d x Y k b C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := (var 0 : PTm (n+1))
    let z := Syn.shift x
    let j := inst2 a i z
    let r := inst2 h i z
    integralRect (Syn.shift p) (scaleMat (natCode (pw (Syn.shift p) j))
      (inst2 w i z) one r) one r ⋏
    modAt (Syn.shift p) (j + Syn.shift l)
      (matMul (inst2 E i z) (Syn.shift Y) r (Syn.shift d) (Syn.shift k))
      (matMul (inst2 F i z) (Syn.shift C) r (Syn.shift b) (Syn.shift k)) r (Syn.shift k))

theorem combine_mod_factor (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] modularFactors p l h w a E F s d x Y k b C) :
    Γ ⊢[PRAAx] modAt p l (matMul (combine h w E s d x) Y s d k)
      (matMul (combine h w F s b x) C s b k) s k := by
  apply modAt_of_rows hp
  unfold rowsAt
  ipra_enter [hi] with [hp] using
    [subst_prime,subst_modAt,subst_nextRow,subst_combine,subst_matMul]
  ipra_scope i sh Δ shifting [x,d,Y,k,b,C]
  have row := f.allOpen.wk.impE hi
  exact congrAt hp (leftAt_cleared hp row.andE₁ row.andE₂)
    (combine_apply h w E d' x' Y' k' hi) (matEq_symm (combine_apply h w F b' x' C' k' hi))

#print axioms rowsAt_at
#print axioms modAt_of_rows
#print axioms combine_mod_factor

end LeanProofs.IPRA.Analysis.RationalRowProducts
