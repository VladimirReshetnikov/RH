import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeComparison

/-! # Use a single grid calculation for the source test at positive degree

The prefactor, exponent and extension data must work for all words.
The two comparisons are tested only on words of the requested degree. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.PTm (num)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalFractions (unitWeight)

variable {M : PRAModel} {x : M.V}

theorem three_source_of_grid (v : FamilyNetwork 1) (b d S s t A W r j : PTm 1) (G : PTm 2)
    (hd : le one d ∈ theory M x) (hr : le one r ∈ theory M x) :
    let p : PTm 1 := num 3
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let R := weightedRoot q p (pred q * primePowerInverse p k two)
    let Z := septicThreeFourth q D R S (primePowerInverse p k (num 32)) k
    let P := sourceJet z b d D R S W (threeExponent v b d S)
    let word := fun e => degreeWord d L e d ∈ theory M x
    let index := fun e => Algebra.FiniteSeries.wordIndex d L e d
    let raw := fun e => wordPowerRead d L (rationalWordTable d L A) (threeGridTable v b d) r e d
    coefficients p A (Algebra.FiniteSeries.wordBlock d L) ∈ theory M x →
    (∀ e, word e → (entry (wordRescale q D R S d L Z P) (index e) ≐
      entry (threeGridProduct v b d S s t A r) (index e)) ∈ theory M x) →
    (∀ e, word e → ((d ≐ num 4*j ⋏ inst2 G e (var 0) ≐ unitWeight (raw e) (pw (num 28) j)) ⋎
      (raw e ≐ scalarZero ⋏ inst2 G e (var 0) ≐ scalarZero)) ∈ theory M x) →
    threeSource v (theory M x) b d G := by
  intro p k q D z L R Z P word index raw ha change value
  have nil : Uses (theory M x) [] := by simp [Uses]
  have base := prepend hd (prepend hr (prepend ha nil))
  have reads := fun (e : PTm 1) (w : word e) =>
    let ctx := prepend w (prepend (change e w) (prepend (value e w) base))
    let h := three_grid_target v b d S s t A W r e j (inst2 G e (var 0))
      (item ctx 3) (item ctx 4) (item ctx 0) (item ctx 5) (item ctx 1) (item ctx 2)
    And.intro (close (maximal M x) ctx h.andE₁) (close (maximal M x) ctx h.andE₂)
  exact ⟨fun e w => (reads e w).1, fun _ => ⟨S,W,fun e w => (reads e w).2⟩⟩

#print axioms three_source_of_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
