import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution

/-! # One slope check for the whole matrix of forms

The reduced equations and their projection, and the integral
twist relation, are still required on each row. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open WordField (paddedDegree)
open ModularArithmetic (period_of_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

def reducedRows (s : CurveBranch) (Ω : Set (Fm PTm 1)) (f : PTm 2) (a : FamilyNetwork 1)
    (H b D I d R S T C X B k P u : PTm 1) : Prop :=
  let z := curveNetwork s a H d
  let q := pw a.p (d+d)
  let F := paddedDegree a.p H I
  let L := volume z.Q b a.m
  let N := wordLength d L
  let U := fieldForms a.p I T H z.Q b a.m (ReducedResidues.labels H) B k
  ∀ i : PTm 1, lt i ((b*a.m)*H) ∈ Ω →
    let A := taylorAt f q D R S N (succ d) (networkForm q D R S d L P i) u
    ∃ Y E : PTm 1, s.equations a.p F (polynomial a.p F) T d L U i C X Y E ∈ Ω ∧
      (projectJet a.p I N A ≐ projectJet a.p I N E) ∈ Ω

theorem curve_rows_of_reduced (s : CurveBranch) (f : PTm 2) (a : FamilyNetwork 1)
    (H b D I d R S T C X B k P u : PTm 1)
    (low : correctionOrder f (pw a.p (d+d)) D u ∈ theory M x)
    (rows : reducedRows s (theory M x) f a H b D I d R S T C X B k P u) :
    let L := volume (curveNetwork s a H d).Q b a.m
    let g := correctionProgram f (pw a.p (d+d)) D R S d L P u
    curveRows s (theory M x) g a H b D I d T C X B k (var 0) := by
  dsimp only
  intro i hi
  obtain ⟨Y,E,eq,read⟩ := rows i hi
  refine ⟨Y,E,?_⟩
  rw [correction_program_at]
  have ctx := prepend low (prepend eq (prepend read (by simp [Uses] : Uses (theory M x) [])))
  have ord := matrix_correction_order f _ _ R S d (volume (curveNetwork s a H d).Q b a.m)
    P _ i (item ctx 0)
  exact close (maximal M x) ctx (.andI ord.andE₁ (.andI ord.andE₂ (.andI (item ctx 1) (item ctx 2))))

def matrixTwists (s : CurveBranch) (Ω : Set (Fm PTm 1)) (p k F R S X d L W a h P : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i W ∈ Ω → relationAtForm s Ω p k F R S d L
    (curveAtForm p k F R S X d L a h (networkForm (pw p k) F R S d L P i))

theorem slope_inputs_of_matrix (s : CurveBranch) (f : PTm 2)
    (p D I R S X d L W a h P u U V : PTm 1)
    (hp : prime p ∈ theory M x) (hd : le one d ∈ theory M x)
    (packet : parameterPacket (pw p (d+d)) p D I R S U V ∈ theory M x)
    (rows : slopeRows f p (d+d) D R S X d a h (s.period p) u ∈ theory M x)
    (rel : matrixTwists s (theory M x) p (d+d) D R S X d L W a h P) :
    let q := pw p (d+d)
    slopeInputs s (theory M x) (matrixProgram q D R S d L P) (correctionProgram f q D R S d L P u)
      p (d+d) D R S X d L W a h (var 0) (var 0) := by
  dsimp only
  intro i hi
  dsimp only
  rw [matrix_program_at,correction_program_at]
  have ctx := prepend hp (prepend hd (prepend packet (prepend rows
    (by simp [Uses] : Uses (theory M x) []))))
  have bounds := (item ctx 2).andE₂.andE₂.andE₂.andE₂.andE₂
  have dim := le_trans Common.one_le_two bounds.andE₁
  have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
  refine ⟨close (maximal M x) ctx (network_form_support _ _ _ _ _ _ _ _),
    close (maximal M x) ctx (network_form_homogeneous _ _ _ _ _ _ _ _),?_,rel i hi⟩
  exact close (maximal M x) ctx (slope_agreement_of_rows f _ _ _ _ _ _ _ _ _ _ _ _ _
    (item ctx 0) hq dim bounds.andE₂.andE₁ (network_form_support _ _ _ _ _ _ _ _)
    (network_form_homogeneous _ _ _ _ _ _ _ _) (item ctx 3))

#print axioms curve_rows_of_reduced
#print axioms slope_inputs_of_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
