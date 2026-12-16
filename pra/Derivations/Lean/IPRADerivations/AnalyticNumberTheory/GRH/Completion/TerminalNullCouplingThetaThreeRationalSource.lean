import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeBaseDivisible
import IPRADerivations.Algebra.FiniteSeries.RationalWordSlice

/-! # A rational source criterion covering every degree at three

At degree zero only the constant coefficient needs to be integral.
At positive degrees the same rational table must work for the whole
slice. Neither branch asks for any modular series data. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open TerminalModelGuard (theory maximal)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis
open RationalDeterminantPrimeIntegral (integral)
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalFractions (unitWeight)

variable {M : PRAModel} {x : M.V}

private theorem prime_three_mem : Primes.prime (num 3) ∈ theory M x :=
  TerminalContext.close (maximal M x) (by simp [TerminalContext.Uses] : TerminalContext.Uses (theory M x) [])
    (prime_num 3 1 (by decide) (by decide) (by decide))

def threeRationalSource (v : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (b d : PTm 1) (G : PTm 2) : Prop :=
  let p : PTm 1 := num 3
  let z := threeNetwork v
  let L := volume z.Q b z.m
  ((d ≐ zero) ∈ Ω → integral p (inst2 G zero (var 0)) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ A j : PTm 1,
    let raw := fun e => wordPowerRead d L (rationalWordTable d L A) (threeGridTable v b d)
      (num 5*(one*one)) e d
    coefficients p A (Algebra.FiniteSeries.wordBlock d L) ∈ Ω ∧
    ∀ e, degreeWord d L e d ∈ Ω →
      ((d ≐ num 4*j ⋏ inst2 G e (var 0) ≐ unitWeight (raw e) (pw (num 28) j)) ⋎
       (raw e ≐ scalarZero ⋏ inst2 G e (var 0) ≐ scalarZero)) ∈ Ω)

theorem three_source_of_rational (v : FamilyNetwork 1) (b d : PTm 1) (G : PTm 2)
    (h : threeRationalSource v (theory M x) b d G) :
    threeSource v (theory M x) b d G := by
  by_cases hd : le one d ∈ theory M x
  · obtain ⟨A,j,ha,read⟩ := h.2 hd
    exact three_source_of_rational_grid v b d A j G hd ha read
  exact ⟨integral_constant_slice (maximal M x) G (num 3) _ d _ (var 0)
    (prime_three_mem (x := x)) h.1 hd,fun pos => (hd pos).elim⟩

/-- A nonzero positive-degree slice must supply just one table and
one degree equation. Zero slices use a constant zero prefactor. -/
theorem three_source_of_live_grid (v : FamilyNetwork 1) (b d : PTm 1) (G : PTm 2) :
    let Ω := theory M x
    let p : PTm 1 := num 3
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let word := fun e => degreeWord d L e d ∈ Ω
    let y := fun e => inst2 G e (var 0)
    ((d ≐ zero) ∈ Ω → integral p (y zero) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, word e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ A j : PTm 1, (d ≐ num 4*j) ∈ Ω ∧
        coefficients p A (Algebra.FiniteSeries.wordBlock d L) ∈ Ω ∧
        ∀ e, word e →
          let u := wordPowerRead d L (rationalWordTable d L A) (threeGridTable v b d) (num 5) e d
          (y e ≐ unitWeight u (pw (num 28) j)) ∈ Ω) →
    threeSource v Ω b d G := by
  intro Ω p z L word y constant grid
  refine three_source_of_rational v b d G ⟨constant,fun hd => ?_⟩
  exact word_slice_of_live (maximal M x) p d L (threeGridTable v b d) (num 5) (num 5*(one*one))
    (num 4) (num 28) y (by ipra_ring) (prime_three_mem (x := x)) (grid hd)

#print axioms three_source_of_rational
#print axioms three_source_of_live_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
