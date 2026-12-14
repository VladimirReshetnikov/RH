import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReducedSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMatrixInputs

/-! # Eliminate the two unknown reduced tables at every matrix row

The arithmetic test compares products in their original coefficient
algebras before retaining coordinates. No multiplicativity of the
projection out of the auxiliary field is used. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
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

def matchedRows (s : CurveBranch) (Ω : Set (Fm PTm 1)) (f : PTm 2) (a : FamilyNetwork 1)
    (H b D I d R S T C X B k P u : PTm 1) : Prop :=
  let z := curveNetwork s a H d
  let q := pw a.p (d+d)
  let F := paddedDegree a.p H I
  let L := volume z.Q b a.m
  let U := fieldForms a.p I T H z.Q b a.m (TerminalVacuumCyclotomicPrimitiveLabels.labels H) B k
  ∀ i : PTm 1, lt i ((b*a.m)*H) ∈ Ω →
    projectedEntries f a.p I q D R S F (polynomial a.p F) T d L
      (networkForm q D R S d L P i) (networkForm a.p F (polynomial a.p F) T d L U i)
      u (s.reducedSeries a.p F (polynomial a.p F) T d C X) ∈ Ω

theorem reduced_rows_iff_matched (s : CurveBranch) (f : PTm 2) (a : FamilyNetwork 1)
    (H c b D I d R S T C X B k P u U V : PTm 1)
    (hp : prime a.p ∈ theory M x) (guard : s.guard a.p ∈ theory M x)
    (hd : le one d ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (packet : parameterPacket (pw a.p (d+d)) a.p D I R S U V ∈ theory M x) :
    reducedRows s (theory M x) f a H b D I d R S T C X B k P u ↔
      matchedRows s (theory M x) f a H b D I d R S T C X B k P u := by
  let v := curveNetwork s a H d
  let L := volume v.Q b a.m
  let F := paddedDegree a.p H I
  let M₀ := fieldForms a.p I T H v.Q b a.m (TerminalVacuumCyclotomicPrimitiveLabels.labels H) B k
  have base := prepend hp (prepend hd (prepend guard (prepend sq (prepend hB (prepend packet
    (by simp [Uses] : Uses (theory M x) []))))))
  have prime := item base 0
  have period := period_of_square _ _ _ _ prime (item base 3) (item base 4)
  have hI := (item base 5).andE₂.andE₂.andE₂.andE₁
  have dim := WordField.padded_degree_of_unit prime period.andE₁ period.andE₂ hI
  have hF := close (maximal M x) base (le_trans hI dim.andE₁)
  have hr := close (maximal M x) base (field_fits a.p F prime)
  have bounds := (item base 5).andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := close (maximal M x) base (le_trans Common.one_le_two bounds.andE₁)
  have hR := close (maximal M x) base bounds.andE₂.andE₁
  have hq := close (maximal M x) base (item base 5).andE₂.andE₁
  constructor
  · intro rows i hi
    obtain ⟨Y,E,data,eq⟩ := rows i hi
    have ctx := prepend hp (prepend hF (prepend hr (prepend guard (prepend hd (prepend data
      (prepend eq (prepend hq (prepend hD (prepend hR (by simp [Uses] : Uses (theory M x) []))))))))))
    have idE := equations_reduced_series s a.p F (polynomial a.p F) T d L M₀ i C X Y E
      (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5)
    have proj := (item ctx 6).eqTrans (jet_map_congr _ _ _ idE)
    exact close (maximal M x) ctx (entries_of_projection f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (item ctx 7) (item ctx 8) (item ctx 9) (item ctx 0).andE₁ (item ctx 1) (item ctx 2)
      (network_form_support _ _ _ _ _ _ _ _) (network_form_homogeneous _ _ _ _ _ _ _ _)
      (network_form_support _ _ _ _ _ _ _ _) (network_form_homogeneous _ _ _ _ _ _ _ _) proj)
  · intro rows i hi
    have ctx := prepend hp (prepend hF (prepend hr (prepend guard (prepend hq (prepend hD
      (prepend hR (prepend (rows i hi) (by simp [Uses] : Uses (theory M x) []))))))))
    have data := equations_computed s a.p F (polynomial a.p F) T d L M₀ i C X
      (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3)
    have proj := projection_of_entries f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (item ctx 4) (item ctx 5) (item ctx 6) (item ctx 0).andE₁ (item ctx 1) (item ctx 2)
      (network_form_support _ _ _ _ _ _ _ _) (network_form_homogeneous _ _ _ _ _ _ _ _)
      (network_form_support _ _ _ _ _ _ _ _) (network_form_homogeneous _ _ _ _ _ _ _ _) (item ctx 7)
    exact ⟨_,_,close (maximal M x) ctx data,close (maximal M x) ctx proj⟩

#print axioms reduced_rows_iff_matched

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
