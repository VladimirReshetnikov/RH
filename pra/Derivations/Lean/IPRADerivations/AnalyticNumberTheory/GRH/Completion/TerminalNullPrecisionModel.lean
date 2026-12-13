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
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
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

private theorem graded_eq_congr {n : ℕ} {Γ : List (Fm PTm n)} {p W D I g z a b : PTm n}
    (hg : Γ ⊢[PRAAx] g ≐ a) (hz : Γ ⊢[PRAAx] z ≐ b)
    (h : Γ ⊢[PRAAx] gradedEquations p W D I a b) :
    Γ ⊢[PRAAx] gradedEquations p W D I g z := by
  ipra_rw [hg,hz] using [subst_gradedEquations]
  exact h

theorem replayed_grade (gen : Generated M x) (p F S H m J N U Y K A B E r Q D I L Z d : PTm 1)
    (hp : prime p ∈ theory M x) (hF : le one F ∈ theory M x) (hI : le I D ∈ theory M x)
    (perm : routes A B Q r ∈ theory M x) (limited : boundedEdges E J r ∈ theory M x)
    (factors : ∀ i : PTm 1, lt i d ∈ theory M x →
      outerFactorRealized (theory M x) p F S H m J N U Y K A B E r Q D I (entry L i) (entry Z i)) :
    gradedList p (pw p J) D I L Z d ∈ theory M x := by
  unfold gradedList
  rw [all_iff gen]
  simp only [Fm.subst_imp,subst_lt,subst_gradedEquations,subst_entry,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero]
  intro i hi
  obtain ⟨s,a,h,C,j,b,l,hs,ha,hh,deg,hj,hl,g,z⟩ := factors i hi
  have nil : Uses (theory M x) [] := by simp [Uses]
  have eqs := prepend g (prepend z nil)
  have bounds := prepend hs (prepend ha (prepend hh (prepend deg (prepend hj (prepend hl eqs)))))
  have use := prepend hp (prepend hF (prepend hI (prepend perm (prepend limited bounds))))
  change gradedEquations p (pw p J) D I (entry L i) (entry Z i) ∈ theory M x
  refine close (maximal M x) use ?_
  refine graded_eq_congr (item use 11) (item use 12) ?_
  exact outer_table_grade p F S H m J N U Y K A B E r Q s a h C j b D I l
    (item use 0) (item use 1) (item use 2) (item use 3) (item use 4) (item use 5) (item use 6)
    (item use 7) (item use 8) (item use 9) (item use 10)

theorem replayed_integral (gen : Generated M x) (p F S H m J N U Y K A B E r Q D I C L Z d : PTm 1)
    (hp : prime p ∈ theory M x) (hF : le one F ∈ theory M x) (hI : le I D ∈ theory M x)
    (scale : scales p D I C ∈ theory M x)
    (perm : routes A B Q r ∈ theory M x) (limited : boundedEdges E J r ∈ theory M x)
    (factors : ∀ i : PTm 1, lt i d ∈ theory M x →
      outerFactorRealized (theory M x) p F S H m J N U Y K A B E r Q D I (entry L i) (entry Z i)) :
    integral p (gradedExponentialTerm p (pw p J) D L Z d) ∈ theory M x := by
  have grade := replayed_grade gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hp hF hI perm limited factors
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend hp (prepend hI (prepend scale (prepend grade nil)))
  have pos := pw_one_le (le_trans Common.one_le_two (item use 0).andE₁) J
  exact close (maximal M x) use (graded_exponential_integral _ _ _ _ _ _ _ _
    (item use 0) pos (item use 2) (item use 1) (item use 3))

#print axioms replayed_grade
#print axioms replayed_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
