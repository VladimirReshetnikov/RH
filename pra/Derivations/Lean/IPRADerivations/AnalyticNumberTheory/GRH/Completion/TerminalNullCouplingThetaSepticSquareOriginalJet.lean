import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSepticSquareTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaOriginalJet

/-! # From the rational quartic grid to an original jet

The only coefficient comparison is rational. At positive degree the
root, the scalar units, the correction, the prefactor and the active
coupling table are all computed before reading a word. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime)
open LeanProofs.IPRA.PTm (num)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalModelNumerals (Generated)
open ExponentialScales (inertDegree inert_degree)
open MinorSubst (volume degreeWord)
open ModularArithmetic (primePowerInverse)
open MonicCoefficients (fourthRelation fourthParameter fourth_relation_lt)
open Coefficients
open LeanProofs.IPRA.Analysis
open RationalPolynomialPrimeIntegral (coefficients)
open RationalDeterminantPrimeIntegral (integral)
open RationalArithmetic (multiply)
open GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalFractions (unitWeight)

variable {M : PRAModel} {x : M.V}

theorem septic_square_original_jet {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17)
    (a : FamilyNetwork 1) (b d I : PTm 1) (G : PTm 2)
    (hd : le one d ∈ theory M x) (cut : lt d (pw (num p₀) a.r) ∈ theory M x) :
    let p := (num p₀ : PTm 1)
    let D := inertDegree p
    let z := squareNetwork a p
    let L := volume z.Q b z.m
    coefficients p I (FiniteSeries.wordBlock d L) ∈ theory M x →
    (∀ e : PTm 1, degreeWord d L e d ∈ theory M x →
      let raw := squareGridRead a p b d I e
      let y := inst2 G e (var 0)
      ∃ j : PTm 1, ((d ≐ num 4*j ⋏ y ≐ unitWeight raw (pw (num 28) j)) ⋎
        (raw ≐ scalarZero ⋏ y ≐ scalarZero)) ∈ theory M x) →
    z.permutation ∈ theory M x ∧ originalJet z (theory M x) b D D d G := by
  intro p D z L hI value
  let k := d+d
  let q := pw p k
  let F := two*(two*D)
  let δ := pred q * num 63
  let Δ := [le one d, lt d (pw p a.r), coefficients p I (FiniteSeries.wordBlock d L)]
  have ctx : Uses (theory M x) Δ := prepend hd (prepend cut (prepend hI (by simp [Uses])))
  have prime := num_prime (Γ := Δ) hp
  have hq := le_trans prime.andE₁ (le_base_pw (le_trans (item ctx 0) (le_add_right d d)))
  have hD := le_trans Common.one_le_two (inert_degree p prime.andE₁)
  have hJ := le_trans Common.one_le_two (doubled_degree D hD)
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have cls := LeanProofs.IPRA.Algebra.PolynomialWords.septic_square_class_num (Γ := Δ) residue
  obtain ⟨m,_,choose⟩ := septic_square_presentations p prime cls
    (LeanProofs.IPRA.Algebra.DividedPowers.Cleared.septic_square_action_classes hp residue)
  let u := pred q * primePowerInverse p k m
  let P := fourthRelation q p D zero u δ
  let X := fourthParameter q p D zero zero u δ
  let U := coeffScale q F u (coeffUnit q F P zero)
  let V := coeffScale q F (pred q * m) (coeffUnit q F P zero)
  have hP := fourth_relation_lt q p D zero u δ (le_trans Common.one_le_two hq)
  obtain ⟨Z,v,β,orbit,index,root,inv,both⟩ := choose d zero zero (item ctx 0)
  obtain ⟨network,Λ,E,low,eq⟩ := both a b zero (item ctx 1)
  have tests := LeanProofs.IPRA.Algebra.PolynomialWords.septic_square_conditions_at prime cls
  obtain ⟨W,read⟩ := septic_square_target p prime tests.andE₁ tests.andE₂ a b d zero zero u β v Z I U V
    (item ctx 0) index root inv orbit (item ctx 2)
  let Y := perturbedJet z b D d F P zero X W Λ E
  have reads (e : PTm 1) (word : degreeWord d L e d ∈ theory M x) :
      integral p (multiply (natCode q) (inst2 G e (var 0))) ∈ theory M x ∧
      ∀ l : PTm 1, (normalizedRead p D d L F P zero X V Y e l ≐
        entry (target p d F P zero (inst2 G e (var 0))) l) ∈ theory M x := by
    obtain ⟨j,matchAt⟩ := value e word
    have test := prepend word (prepend matchAt ctx)
    have h := ((read e j (inst2 G e (var 0))).wk.wk.impE (item test 0)).impE (item test 1)
    exact And.intro (close (maximal M x) test h.andE₁)
      (fun l : PTm 1 => close (maximal M x) test
        (normalized_read_of_entry p D d L F P zero X V Y _ e l _ (eq W).wk.wk h.andE₂))
  refine ⟨close (maximal M x) ctx network.andE₁, fun e w => (reads e w).1, ?_⟩
  intro _
  exact ⟨F,P,zero,X,U,V,W,Λ,E,close (maximal M x) ctx hF, close (maximal M x) ctx hP,
    close (maximal M x) ctx root, close (maximal M x) ctx inv, close (maximal M x) ctx low,
    fun e l w _ => (reads e w).2 l⟩

/-- One integral table, selected before the word, and one rational comparison per word. -/
def squareGridMatch (a : FamilyNetwork 1) (p : PTm 1) (Ω : Set (Fm PTm 1)) (b d : PTm 1)
    (G : PTm 2) : Prop :=
  let z := squareNetwork a p
  let L := volume z.Q b z.m
  ∃ I : PTm 1, coefficients p I (FiniteSeries.wordBlock d L) ∈ Ω ∧
    (∀ e : PTm 1, degreeWord d L e d ∈ Ω →
      let raw := squareGridRead a p b d I e
      let y := inst2 G e (var 0)
      ∃ j : PTm 1, ((d ≐ num 4*j ⋏ y ≐ unitWeight raw (pw (num 28) j)) ⋎
        (raw ≐ scalarZero ⋏ y ≐ scalarZero)) ∈ Ω)

/-- At zero degree only scalar integrality is needed. -/
theorem septic_square_grid_comparison {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17)
    (a : FamilyNetwork 1) (gen : Generated M x) (b d : PTm 1) (G : PTm 2)
    (cut : lt d (pw (num p₀) a.r) ∈ theory M x) :
    let p := (num p₀ : PTm 1)
    let D := inertDegree p
    let z := squareNetwork a p
    let L := volume z.Q b z.m
    (le one d ∈ theory M x → squareGridMatch a p (theory M x) b d G) →
    (le one d ∉ theory M x → ∀ e : PTm 1, degreeWord d L e d ∈ theory M x →
      integral p (multiply (natCode (pw p (d+d))) (inst2 G e (var 0))) ∈ theory M x) →
    comparison z (theory M x) b D d G := by
  intro p D z L pos initial
  by_cases hd : le one d ∈ theory M x
  · obtain ⟨I,hI,matchAt⟩ := pos hd
    obtain ⟨perm,jet⟩ := septic_square_original_jet hp residue a b d I G hd cut hI matchAt
    have ctx : Uses (theory M x) [] := by simp [Uses]
    have prime := num_prime (Γ := ([] : List (Fm PTm 1))) hp
    exact comparison_of_original_jet z gen b D D (p+one) d G (close (maximal M x) ctx prime)
      perm (close (maximal M x) ctx (ExponentialScales.inert p prime)) jet
  · exact ⟨initial hd, fun h => (hd h).elim⟩

#print axioms septic_square_grid_comparison
#print axioms septic_square_original_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
