import IPRADerivations.Foundations.GeneratedModels.BoundedConnectives
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionReduction

/-! Assemble a weighted expansion of the actual outer coefficients
computed modulo p^(H+2). Any choice of higher digits for each raw
coordinate gives the same normalized result modulo p^(H+1). -/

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
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_test_iff)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open TerminalJetExponential (scales)
open RationalDeterminantPrimeIntegral (integral)
open RationalDeterminantPrimeCongruence (sameResidueModulo)
open Primes (prime)

variable {M : PRAModel} {x : M.V}

def outerExpansionRealized (Ω : Set (Fm PTm 1))
    (p F S H m J N U Y K A B E r Q D I L X T : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i T ∈ Ω →
    integral p (fstT (entry X i)) ∈ Ω ∧
    ∀ j : PTm 1, lt j (sndT (entry L i)) ∈ Ω →
      outerFactorRealized Ω p F S H m J N U Y K A B E r Q D I
        (entry (fstT (entry L i)) j) (entry (sndT (entry X i)) j)

theorem replayed_precision
    (p F S H m J N U Y K A B E r Q D I L X T R : PTm 1)
    (hp : prime p ∈ theory M x) (hF : le one F ∈ theory M x) (hI : le I D ∈ theory M x)
    (perm : routes A B Q r ∈ theory M x) (limited : boundedEdges E J r ∈ theory M x)
    (rows : outerExpansionRealized (theory M x) p F S (succ H) m J N U Y K A B E r Q D I L X T) :
    expansionPrecision p (succ H) (pw p J) D I L X
      (reselect (pw p (succ (succ H))) L X R T) T ∈ theory M x := by
  unfold expansionPrecision
  refine (bounded_test_iff M x _ ?_ T).mpr ?_
  · exact .and (.qf ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩,trivial⟩)
      (.and (.all _ (.qf ⟨trivial,trivial⟩)) (.all _ (.qf trivial)))
  simp only [subst_expansionMatch,subst_entry,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero]
  intro i hi
  obtain ⟨weight,factors⟩ := rows i hi
  have grade := replayed_grade p F S (succ H) m J N U Y K A B E r Q D I
    (fstT (entry L i)) (sndT (entry X i)) (sndT (entry L i)) hp hF hI perm limited factors
  have use := ipra_uses [hp, hi, weight, grade]
  exact of_derivation use (reselect_match p (succ H) (pw p J) D I L X R T i
    (item use 0) (item use 1) (item use 2) (item use 3))

theorem replayed_expansion
    (p F S H m J N U Y K A B E r Q D I C L X T R : PTm 1)
    (hp : prime p ∈ theory M x) (hF : le one F ∈ theory M x) (hI : le I D ∈ theory M x)
    (scale : scales p D I C ∈ theory M x)
    (perm : routes A B Q r ∈ theory M x) (limited : boundedEdges E J r ∈ theory M x)
    (rows : outerExpansionRealized (theory M x) p F S (succ H) m J N U Y K A B E r Q D I L X T) :
    sameResidueModulo p (pw p (succ H)) (expansionSum p (pw p J) D L X T)
      (expansionSum p (pw p J) D L (reselect (pw p (succ (succ H))) L X R T) T) ∈ theory M x := by
  have agree := replayed_precision p F S H m J N U Y K A B E r Q D I L X T R
    hp hF hI perm limited rows
  have use := ipra_uses [hp, hI, scale, agree]
  have pos := pw_one_le (le_trans Common.one_le_two (item use 0).andE₁) J
  exact of_derivation use (precision_sum _ _ _ _ _ _ _ _ _ _
    (item use 0) pos (item use 2) (item use 1) (item use 3))

#print axioms replayed_precision
#print axioms replayed_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
