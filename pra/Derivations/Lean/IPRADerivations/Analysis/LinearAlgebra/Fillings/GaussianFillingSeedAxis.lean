import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagScalar
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGeometricDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedIndex
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSelectorMinimum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSimpleEigenvalue

/-! # A grouped diagonal isolates the initial filling

The diagonal with entries 2^i records the sum of all selected rows
as its exponent. Increasing selections attain the minimum exactly
at the initial filling, so its entry is a simple eigenvalue. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingExtension (fits subst_fits)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (subst_delta)
open GaussianRationalFiniteProduct (product_canonical)
open GaussianRationalHorner (canonical_congr subst_canonical)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianSimpleEigenvalue (simple axis preserves_axis)
open SpreadCodedMatrixAlgebra (matScale)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same subst_same flip)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y B i : PTm n} {g : PTm 2}

theorem seed_axis (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d) :
    Γ ⊢[PRAAx] axis (seed D d) (retainedFillingCount D d) (seedIndex D d) := by
  unfold axis
  ipra_enter [hi] with [hd,fit] using [subst_fillingValid,subst_fits,subst_cell,subst_delta,
    subst_seed,subst_seedIndex,subst_retainedFillingCount]
  exact seed_delta hd fit hi

theorem geometric_minimum (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (eq : Γ ⊢[PRAAx] entry (geometricWeights D d) i ≐ entry (geometricWeights D d) (seedIndex D d)) :
    Γ ⊢[PRAAx] i ≐ seedIndex D d := by
  have h := seedIndex_spec hd fit
  have e := power_two_injective (ipra_chain [← geometricWeight_at hd hi,eq,geometricWeight_at hd h.andE₁])
  have base := decoded_selector_eq h.andE₂
  exact decoded_selector_unique hi h.andE₁ (e.eqTrans base) base

theorem simple_seed (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d) :
    Γ ⊢[PRAAx] simple (geometricWeights D d) (retainedFillingCount D d) (seedIndex D d) := by
  unfold simple
  ipra_enter [hi] with [hd,fit] using [subst_fillingValid,subst_fits,subst_canonical,subst_entry,
    subst_geometricWeights,subst_seedIndex,subst_retainedFillingCount]
  refine .andI ?_ (.impI (geometric_minimum hd.wk fit.wk hi.wk Prf.hyp0))
  exact canonical_congr (diagonalWeights_at _ _ _ hi) (product_canonical _ _ _)

def seedScalar (D d B : PTm n) :=
  let r := retainedFillingCount D d
  cell (rightMap B (seed D d) r r one) (seedIndex D d) zero

ipra_subst seedScalar

theorem scalar_on_seed (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (comm : Γ ⊢[PRAAx] commutesGrouped g B D d y) :
    let r := retainedFillingCount D d
    Γ ⊢[PRAAx] same (rightMap B (seed D d) r r one)
      (matScale (seedScalar D d B) (seed D d) r one) r one := by
  have action := commutesGrouped_at (geometricInputs E M) comm
  ipra_rw [grouped_geometric_operator hd c h] at action using [subst_same,subst_rightMap]
  exact preserves_axis (seedIndex_spec hd fit).andE₁ (seed_axis hd fit) (simple_seed hd fit) (flip action)

#print axioms seed_axis
#print axioms geometric_minimum
#print axioms simple_seed
#print axioms subst_seedScalar
#print axioms scalar_on_seed

end LeanProofs.IPRA.Analysis.GaussianFillingAction
