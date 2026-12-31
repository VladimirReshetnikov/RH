import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingOccupancy
import IPRADerivations.Combinatorics.Multinomial.MonomialBound

/-! # A uniform monomial bound for decoded fillings

The factorial cost comes from the initial segments of the row indices
in each column. It depends only on the prescribed heights, so the same
bound applies to every retained filling. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingOccupancy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (initial)
open LeanProofs.IPRA.Combinatorics.FactorialMajorization (factorials)
open LeanProofs.IPRA.Combinatorics.Multinomial.MonomialBound (mixed of_factorial_le)
open Products (fact)
open TerminalFillingDiagramRows (decodedFilling)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d N i x : PTm n} {h : PTm 2}

/-- For row weights `sᵢ` with multiplicities `μᵢ` and column heights of
total size `E` and conjugate partition `λ`,
`E! ∏ sᵢ^μᵢ ≤ (∏ λᵢ!) (∑ sᵢ)^E`. -/
theorem decoded_monomial_le (s : PTm 2) (y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (schedule : Γ ⊢[PRAAx] fits D d N h x) :
    let E := ap2 (sumF h) d x
    let μ := oB (incidence h)
    let z := pairT d (pairT x (decodedFilling D d i))
    let F := ap2 (prodF (factorials (oB (initial h)))) N (pairT d x)
    Γ ⊢[PRAAx] le (fact E * ap2 (prodF (mixed s μ)) N (pairT y z))
      (F * pw (ap2 (sumF s) N y) E) :=
  of_factorial_le s _ N y _ (decoded_total hd hi schedule) (decoded_factorial_le hd hi schedule)

#print axioms decoded_monomial_le

end LeanProofs.IPRA.Analysis.GaussianFillingOccupancy
