import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixIntegralityTactic
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictionCorrection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyOverlap

/-! # Clearing an adjoint with scaled dual columns

Suppose Eᵀ H = h I and h E is integral. Testing the adjoint against
these columns supplies two factors of h. A single scalar a clearing G
then makes a h² B B* integral for integral B. For the associated form
G (a h² B B*) the remaining denominator is charged only on the input
columns or on the intermediate space, whichever is smaller. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_refl)
open RationalLocalClearing (restrictionCost cost_of_scaled cost_of_scaled_factor)
open RationalLocalLattice (rowBasisSpan rowBasisSpan_integral)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_scaleMat)
open RationalMetricTraceInequalities (rectMetricAdjoint rectMetricAdjoint_pair)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E G H B m s a h k d : PTm n}

theorem scaled_adjoint_columns (a G B m : PTm n)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (dual : Γ ⊢[PRAAx] matEq (matMul (transpose E s s) H s s s)
      (scaleMat h (identityMat s) s s) s s) :
    let F := matMul B (scaleMat h E s s) m s s
    Γ ⊢[PRAAx] matEq (scaleMat (multiply a (multiply h h)) (rectMetricAdjoint G H B m s) s m)
      (matMul (transpose F m s) (scaleMat a G m m) s m m) s m := by
  intro F
  have read : Γ ⊢[PRAAx] matEq (matMul (transpose F m s) G s m m)
      (scaleMat (multiply h h) (rectMetricAdjoint G H B m s) s m) s m := by
    refine matEq_trans ?_ (scaleMat_scaleMat h h _ s m)
    unfold F
    ipra_mat_expr [matEq_symm (rectMetricAdjoint_pair G H B m s hn), dual]
  exact matEq_symm (ipra_chain matEq_trans [scaleMat_mul_left a (transpose F m s) G s m m,
    scaleMat_congr_matEq (rationalEq_refl a) read, scaleMat_scaleMat a (multiply h h) _ s m])

theorem scaled_energy_integral (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (dual : Γ ⊢[PRAAx] matEq (matMul (transpose E s s) H s s s)
      (scaleMat h (identityMat s) s s) s s)
    (ie : Γ ⊢[PRAAx] integralRect p (scaleMat h E s s) s s)
    (ib : Γ ⊢[PRAAx] integralRect p B m s)
    (ig : Γ ⊢[PRAAx] integralRect p (scaleMat a G m m) m m) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (multiply a (multiply h h)) (energy G H B m s) m m) m m := by
  let c := multiply a (multiply h h)
  have eq := matEq_symm (scaleMat_mul_left (Γ := Γ) c B (rectMetricAdjoint G H B m s) m s m)
  have adj := scaled_adjoint_columns a G B m hn dual
  unfold energy
  ipra_mat_integral using matEq_trans eq (matMul_congr_right B m s m adj)

/-- The weighted form may be integral even if G or B separately has denominators. -/
theorem scaled_energy_form_integral (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (dual : Γ ⊢[PRAAx] matEq (matMul (transpose E s s) H s s s)
      (scaleMat h (identityMat s) s s) s s)
    (test : Γ ⊢[PRAAx] integralRect p (matMul B (scaleMat h E s s) m s s) m s)
    (weight : Γ ⊢[PRAAx] integralRect p (matMul G B m m s) m s)
    (ig : Γ ⊢[PRAAx] integralRect p (scaleMat a G m m) m m) :
    let U := scaleMat (multiply a (multiply h h)) (energy G H B m s) m m
    Γ ⊢[PRAAx] integralRect p (matMul G U m m m) m m := by
  intro U
  have eq : Γ ⊢[PRAAx] matEq (matMul G U m m m)
      (matMul (matMul G B m m s) (scaleMat (multiply a (multiply h h))
        (rectMetricAdjoint G H B m s) s m) m s m) m m := by
    unfold U energy
    ipra_mat_expr
  have adj := scaled_adjoint_columns a G B m hn dual
  ipra_mat_integral using matEq_trans eq (matMul_congr_right (matMul G B m m s) m s m adj)

theorem scaled_energy_form_cost (V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (wd : Γ ⊢[PRAAx] le k m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (dual : Γ ⊢[PRAAx] matEq (matMul (transpose E s s) H s s s)
      (scaleMat h (identityMat s) s s) s s)
    (ie : Γ ⊢[PRAAx] integralRect p (scaleMat h E s s) s s)
    (ib : Γ ⊢[PRAAx] integralRect p B m s)
    (ig : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode d) G m m) m m) :
    let c := multiply (natCode d) (multiply h h)
    let U := scaleMat c (energy G H B m s) m m
    let fee := restrictionCost p (matMul G U m m m) V m m k
    Γ ⊢[PRAAx] le fee (k * val p d) ⋏ le fee (s * val p d) := by
  intro c U fee
  let S := rowBasisSpan p V m k
  let Y := matMul (matMul G U m m m) S m m k
  have iu : Γ ⊢[PRAAx] integralRect p U m m := scaled_energy_integral hp hn dual ie ib ig
  have eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode d) Y m k)
      (matMul (matMul (scaleMat (natCode d) G m m) U m m m) S m m k) m k := by
    unfold Y
    ipra_mat_expr
  have clear : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode d) Y m k) m k := by
    ipra_mat_integral [rowBasisSpan_integral p V m k hp wd] using eq
  have fac : Γ ⊢[PRAAx] matEq (matMul (matMul G B m m s)
      (matMul (scaleMat c (rectMetricAdjoint G H B m s) s m) S s m k) m s k) Y m k := by
    dsimp only [Y,U,energy]
    ipra_mat_expr
  exact .andI (cost_of_scaled p Y m k d hp hd clear) (cost_of_scaled_factor hp hd clear fac)

#print axioms scaled_adjoint_columns
#print axioms scaled_energy_integral
#print axioms scaled_energy_form_integral
#print axioms scaled_energy_form_cost

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
