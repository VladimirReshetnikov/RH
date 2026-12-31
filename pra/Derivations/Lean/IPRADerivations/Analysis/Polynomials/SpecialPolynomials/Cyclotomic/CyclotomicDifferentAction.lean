import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicIntegralAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCommutation
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDifferent

/-! # Integral actions of the cyclotomic different and its cofactor

In the power basis, multiplication by X Φ′ and by its computed cofactor
compose in either order to multiplication by the conductor P. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticBounds (natCode)
open GaussianScalarDiagonalDeterminant (diagonal)
open RationalGaussianEmbedding (embed)
open RationalSquareComposition (same mul trans symm)
open SpreadNeighborIntegral (integer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace CyclotomicTraceDerivative

open CyclotomicCompositeValues (phi_degree_positive)
open CyclotomicProgramTable (cyclotomicDegree cyclotomicRow cyclotomic_row_length
  cyclotomic_row_shape cyclotomic_row_integer)
open RationalMonicAction (action scalar_of_values)
open TerminalVacuumCyclotomicDifferent (different cofactor different_product)

theorem different_action (k : PTm n) :
    let P := succ k
    let m := cyclotomicDegree P
    let F := cyclotomicRow P
    Γ ⊢[PRAAx] same (mul (action F (different k) m) (action F (cofactor k) m) m)
      (diagonal (embed (natCode P)) m m) m := by
  intro P m F
  have hm := phi_degree_positive P (Common.one_le_succ (Γ := Γ) k)
  have e := RationalMonicAction.product F (different k) (cofactor k) m hm
    (cyclotomic_row_length P) (cyclotomic_row_shape P)
  have h := scalar_of_values (Γ := Γ) F
    (RationalMonicSplitProduct.productRemainder F (different k) (cofactor k) m)
    m (embed (natCode P)) hm (different_product (Γ := Γ) k).andE₂.andE₂
  exact trans (symm e) h

theorem cofactor_action (k : PTm n) :
    let P := succ k
    let m := cyclotomicDegree P
    let F := cyclotomicRow P
    Γ ⊢[PRAAx] same (mul (action F (cofactor k) m) (action F (different k) m) m)
      (diagonal (embed (natCode P)) m m) m := by
  intro P m F
  exact trans (RationalMonicCommutation.commute F (cofactor k) (different k) m)
    (different_action k)

theorem different_integer_at (k i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (cyclotomicDegree (succ k)))
    (hj : Γ ⊢[PRAAx] lt j (cyclotomicDegree (succ k))) :
    Γ ⊢[PRAAx] integer (cell (action (cyclotomicRow (succ k)) (different k)
      (cyclotomicDegree (succ k))) i j) :=
  RationalMonicAction.integer_at _ _ _ _ _ (cyclotomic_row_integer (succ k))
    (different_product k).andE₁ hi hj

theorem cofactor_integer_at (k i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (cyclotomicDegree (succ k)))
    (hj : Γ ⊢[PRAAx] lt j (cyclotomicDegree (succ k))) :
    Γ ⊢[PRAAx] integer (cell (action (cyclotomicRow (succ k)) (cofactor k)
      (cyclotomicDegree (succ k))) i j) :=
  RationalMonicAction.integer_at _ _ _ _ _ (cyclotomic_row_integer (succ k))
    (different_product k).andE₂.andE₁ hi hj

#print axioms different_action
#print axioms cofactor_action
#print axioms different_integer_at
#print axioms cofactor_integer_at

end CyclotomicTraceDerivative

end LeanProofs.IPRA.Analysis
