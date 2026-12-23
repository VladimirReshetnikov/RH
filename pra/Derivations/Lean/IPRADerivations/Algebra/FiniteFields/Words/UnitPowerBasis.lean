import IPRADerivations.Algebra.FiniteFields.Words.UnitPowerMatrix
import IPRADerivations.Algebra.FiniteFields.Words.UnitPowerSeparation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedColumnKernel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisLift

/-! # Inverting the signed orbit matrix

Each block reads a pair of polynomials at one orbit leader.
The root bound detects a zero input column. The row count then
gives an inverse at the residue level, and hence for every matrix
lifting these same blocks at positive prime-power precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open ModularArithmetic.PackedRectangle
open ReducedResidues.UnitOrbit (cycleCount subst_cycleCount)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H z b D x X k U : PTm n} {f : PTm 2}

theorem zero_of_column (cfg : Γ ⊢[PRAAx] signedOrbit p d H z b D)
    (hx : Γ ⊢[PRAAx] lt X (size p (two * phi D) one))
    (kill : Γ ⊢[PRAAx] mul p (d * cycleCount f D (p*p) x) (two * phi D) one
      (matrix f p d H z b D x) X ≐ zero) : Γ ⊢[PRAAx] X ≐ zero := by
  have hp := WordField.pos cfg.andE₁
  have a := lt_congr (.eqRefl _) (Common.pw_one _) (upperPart_lt (phi D) (phi D) one X hp)
  have c := lt_congr (.eqRefl _) (Common.pw_one _) (lowerPart_lt (phi D) (phi D) one X hp)
  have both := zero_of_test cfg a c (test_of_kernel cfg hx kill)
  have split : Γ ⊢[PRAAx] two * phi D ≐ phi D + phi D := by ipra_ring
  exact zero_of_parts hp split hx both.andE₁ both.andE₂

theorem column_kernel (f : PTm 2) (x : PTm n) (cfg : Γ ⊢[PRAAx] signedOrbit p d H z b D) :
    Γ ⊢[PRAAx] trivialColumns p (d * cycleCount f D (p*p) x) (two * phi D)
      (matrix f p d H z b D x) := by
  unfold trivialColumns
  ipra_enter [hx,kill] with [cfg] using
    [subst_signedOrbit,subst_matrix,subst_size,subst_mul,subst_cycleCount,phi,subst_ap2]
  exact zero_of_column cfg hx kill

theorem matrix_basis (cfg : Γ ⊢[PRAAx] signedOrbit p d H z b D)
    (dim : Γ ⊢[PRAAx] d * cycleCount f D (p*p) x ≐ two * phi D) :
    let M := matrix f p d H z b D x
    let N := two * phi D
    Γ ⊢[PRAAx] basisChange p N M (frameInverse p N N M) := by
  have ht := matrix_lt f d H z b D x (WordField.pos cfg.andE₁)
  have col := column_kernel f x cfg
  ipra_rw [dim] at ht using [subst_size]
  ipra_rw [dim] at col using [subst_trivialColumns]
  exact basisChange_of_columns (WordField.base cfg.andE₁) ht col

theorem lifted_basis (cfg : Γ ⊢[PRAAx] signedOrbit p d H z b D)
    (dim : Γ ⊢[PRAAx] d * cycleCount f D (p*p) x ≐ two * phi D)
    (hk : Γ ⊢[PRAAx] le one k) (hu : Γ ⊢[PRAAx] lt U (size (pw p k) (two * phi D) (two * phi D)))
    (e : Γ ⊢[PRAAx] changeBase (pw p k) p (two * phi D) (two * phi D) U ≐
      matrix f p d H z b D x) :
    let M := matrix f p d H z b D x
    let N := two * phi D
    let V := frameInverse (pw p k) N N U
    Γ ⊢[PRAAx] basisChange (pw p k) N U V ⋏
      changeBase (pw p k) p N N V ≐ frameInverse p N N M := by
  have hp := WordField.base cfg.andE₁
  have low := matrix_basis cfg dim
  have high := basisChange_lift hp hk hu e low
  exact .andI high (changeBase_inverse hp (le_trans hp (le_base_pw hk)) (Common.dvd_pw p hk)
    high e low)

#print axioms zero_of_column
#print axioms column_kernel
#print axioms matrix_basis
#print axioms lifted_basis

end LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers
