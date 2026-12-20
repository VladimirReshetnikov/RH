import IPRADerivations.Foundations.GeneratedModels.TermInduction
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.PowerIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullOuterGrade

/-! A product whose factors are coordinates of actual replayed outer
couplings. The lists of grades and coordinates are coded. The site,
edge, height, monomial and coordinate witnesses can all be chosen
separately for each factor, even for internally long products. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open TerminalJetExponential (scales)
open RationalDeterminantPrimeIntegral (integral)
open Primes (prime)

variable {M : PRAModel} {x : M.V}

def outerFactorRealized (Ω : Set (Fm PTm 1))
    (p F S H m J N U Y K A B E r Q D I g z : PTm 1) : Prop :=
  ∃ s a h C j b l : PTm 1,
    let t := entry (entry A a) s
    let V := replayTable p F S H m J U Y K A B E N r
    let X := outerCoefficient p F S H C (V s) (entry (V t) h) N j m
    lt s Q ∈ Ω ∧ lt a r ∈ Ω ∧ le h N ∈ Ω ∧
    (outerDegree C N ≐ pw p (entry E a)) ∈ Ω ∧ lt j h ∈ Ω ∧ lt l F ∈ Ω ∧
    (g ≐ outerGrade p F S m J N U Y K A B E r s t h C j b D I) ∈ Ω ∧ (z ≐ entry X l) ∈ Ω

open GradedExponential (graded_eq_congr)

theorem replayed_grade (p F S H m J N U Y K A B E r Q D I L Z d : PTm 1)
    (hp : prime p ∈ theory M x) (hF : le one F ∈ theory M x) (hI : le I D ∈ theory M x)
    (perm : routes A B Q r ∈ theory M x) (limited : boundedEdges E J r ∈ theory M x)
    (factors : ∀ i : PTm 1, lt i d ∈ theory M x →
      outerFactorRealized (theory M x) p F S H m J N U Y K A B E r Q D I (entry L i) (entry Z i)) :
    gradedList p (pw p J) D I L Z d ∈ theory M x := by
  unfold gradedList
  refine bounded M x _ ?_ d ?_
  · exact ⟨trivial,trivial⟩
  simp only [subst_gradedEquations,subst_entry,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero]
  intro i hi
  obtain ⟨s,a,h,C,j,b,l,hs,ha,hh,deg,hj,hl,g,z⟩ := factors i hi
  have use := ipra_uses [hp, hF, hI, perm, limited, hs, ha, hh, deg, hj, hl, g, z]
  refine of_derivation use ?_
  refine graded_eq_congr (item use 11) (item use 12) ?_
  exact outer_table_grade p F S H m J N U Y K A B E r Q s a h C j b D I l
    (item use 0) (item use 1) (item use 2) (item use 3) (item use 4) (item use 5) (item use 6)
    (item use 7) (item use 8) (item use 9) (item use 10)

theorem replayed_integral (p F S H m J N U Y K A B E r Q D I C L Z d : PTm 1)
    (hp : prime p ∈ theory M x) (hF : le one F ∈ theory M x) (hI : le I D ∈ theory M x)
    (scale : scales p D I C ∈ theory M x)
    (perm : routes A B Q r ∈ theory M x) (limited : boundedEdges E J r ∈ theory M x)
    (factors : ∀ i : PTm 1, lt i d ∈ theory M x →
      outerFactorRealized (theory M x) p F S H m J N U Y K A B E r Q D I (entry L i) (entry Z i)) :
    integral p (gradedExponentialTerm p (pw p J) D L Z d) ∈ theory M x := by
  have grade := replayed_grade p F S H m J N U Y K A B E r Q D I L Z d
    hp hF hI perm limited factors
  have use := ipra_uses [hp, hI, scale, grade]
  have pos := pw_one_le (le_trans Common.one_le_two (item use 0).andE₁) J
  exact of_derivation use (graded_exponential_integral _ _ _ _ _ _ _ _
    (item use 0) pos (item use 2) (item use 1) (item use 3))

#print axioms replayed_grade
#print axioms replayed_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
