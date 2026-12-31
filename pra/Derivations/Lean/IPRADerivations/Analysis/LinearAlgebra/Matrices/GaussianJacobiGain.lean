import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiUpdate

/-! # The computed two-column Jacobi step

A single comparison of the squared real pairing with 1/Q² supplies
the pivot test. The two selected columns preserve their total squared
length and increase the sum of their fourth powers by more than 1/Q². -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open GaussianMatrixEnergy (column subst_column)
open GaussianRationalMetric (squaredTolerance)
open GaussianRationalRelativeNormAlgebra (tolerance_nonneg)
open RationalArgmin (rationalLE rationalEq)
open RationalArithmetic (add)
open RationalDivision (positive subtract)
open RationalJacobi (rotation shrinks firstDiag secondDiag pivot twice spread energy
  step pivot_positive spread_gain energy_preserved strict_gain cosine sine
  subst_cosine subst_sine subst_spread)
open RationalOrderLaws (rationalLE_of_rationalEq_left)
open RationalScalarRing

variable {n : ℕ} {Γ : List (Fm PTm n)} {T U m k i j c s Q : PTm n}

def pairSpread (T m i j : PTm n) := spread (column T m i) (column T m j)

def update (T m k i j : PTm n) :=
  let h := subtract (column T m i) (column T m j)
  let p := cross T m i j
  turn T m k i j (cosine h p) (sine h p)

ipra_subst pairSpread [subst_spread,subst_column]
ipra_subst update [subst_turn,subst_cosine,subst_sine,subst_column,subst_cross]

theorem columns_total (e : Γ ⊢[PRAAx] columns T U m i j c s) (rot : Γ ⊢[PRAAx] rotation c s) :
    Γ ⊢[PRAAx] rationalEq (add (column U m i) (column U m j)) (add (column T m i) (column T m j)) := by
  have h := sound rot
  apply derive
  rw [value_add,sound e.andE₁,sound e.andE₂.andE₁]
  ipra_scalar_norm [firstDiag,secondDiag,twice,spread] at h ⊢
  linear_combination (value Γ (column T m i) + value Γ (column T m j)) * h

theorem columns_energy (e : Γ ⊢[PRAAx] columns T U m i j c s) (rot : Γ ⊢[PRAAx] rotation c s) :
    Γ ⊢[PRAAx] rationalEq (energy (column U m i) (column U m j) (cross U m i j))
      (energy (column T m i) (column T m j) (cross T m i j)) := by
  have eq := sound (energy_preserved (column T m i) (column T m j) (cross T m i j) rot)
  apply derive
  ipra_scalar_norm [energy,spread,twice,RationalJacobi.sq] at eq ⊢
  rw [sound e.andE₁,sound e.andE₂.andE₁,sound e.andE₂.andE₂]
  exact eq

theorem columns_shrink (e : Γ ⊢[PRAAx] columns T U m i j c s)
    (small : Γ ⊢[PRAAx] shrinks (subtract (column T m i) (column T m j)) (cross T m i j) c s) :
    Γ ⊢[PRAAx] rationalLE (RationalJacobi.sq (twice (cross U m i j))) (RationalJacobi.sq (cross T m i j)) := by
  refine rationalLE_of_rationalEq_left ?_ small
  apply derive
  ipra_scalar_norm [RationalJacobi.sq,twice]
  rw [sound e.andE₂.andE₂]

theorem update_gain (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) (hp : Γ ⊢[PRAAx] positive (RationalJacobi.sq (cross T m i j))) :
    let V := update T m k i j
    Γ ⊢[PRAAx] rationalEq (add (column V m i) (column V m j)) (add (column T m i) (column T m j)) ⋏
      rationalLE (RationalJacobi.sq (twice (cross V m i j))) (RationalJacobi.sq (cross T m i j)) ⋏
      rationalLE (add (pairSpread T m i j) (RationalJacobi.sq (cross T m i j))) (pairSpread V m i j) := by
  let h := subtract (column T m i) (column T m j)
  let p := cross T m i j
  have r := step h hp
  have e := turn_columns T m (cosine h p) (sine h p) hi hj hne
  have small := columns_shrink e r.andE₂
  exact .andI (columns_total e r.andE₁) (.andI small (spread_gain (columns_energy e r.andE₁) small))

theorem update_increment (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) (hq : Γ ⊢[PRAAx] le one Q)
    (large : Γ ⊢[PRAAx] neg (rationalLE (RationalJacobi.sq (cross T m i j)) (squaredTolerance one Q))) :
    Γ ⊢[PRAAx] positive (subtract (pairSpread (update T m k i j) m i j)
      (add (pairSpread T m i j) (squaredTolerance one Q))) :=
  strict_gain (update_gain hi hj hne (pivot_positive (tolerance_nonneg one hq) large)).andE₂.andE₂ large

#print axioms subst_pairSpread
#print axioms subst_update
#print axioms columns_total
#print axioms columns_energy
#print axioms columns_shrink
#print axioms update_gain
#print axioms update_increment

end LeanProofs.IPRA.Analysis.GaussianJacobi
