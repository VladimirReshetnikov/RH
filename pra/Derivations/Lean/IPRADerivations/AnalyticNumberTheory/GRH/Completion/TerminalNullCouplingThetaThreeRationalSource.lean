import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeBaseDivisible
import IPRADerivations.Algebra.FiniteSeries.RationalWordTable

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
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis
open RationalDeterminantPrimeIntegral (integral)
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalFractions (unitWeight)

variable {M : PRAModel} {x : M.V}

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
  have nil : Uses (theory M x) [] := by simp [Uses]
  have hz : (d ≐ zero) ∈ theory M x := by
    rcases TerminalContext.split (maximal M x) (close (maximal M x) nil (zero_or_succ d)) with z | s
    · exact z
    exact (hd (close (maximal M x) (prepend s nil) (Common.one_le_of_pos Prf.hyp0))).elim
  refine ⟨?_,fun pos => (hd pos).elim⟩
  intro e w
  have ctx := prepend w (prepend hz (prepend (h.1 hz) nil))
  exact close (maximal M x) ctx (integral_word_constant G (num 3) _ _ _ _ _ _
    (prime_num 3 1 (by decide) (by decide) (by decide)) (item ctx 0) (item ctx 1) (item ctx 2))

#print axioms three_source_of_rational

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
