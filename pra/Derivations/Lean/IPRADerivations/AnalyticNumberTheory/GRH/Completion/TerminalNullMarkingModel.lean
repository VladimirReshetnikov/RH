import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkingSite

/-! On a valid network the row identities require no additional
witness. Generation allows a separate coefficient check at each index. -/

set_option autoImplicit false
set_option maxHeartbeats 2430000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (subst_cell)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem row_in_model (a : Family 1) (g : Generated M x) (q i : PTm 1)
    (hq : le one q ∈ theory M x) (valid : a.valid ∈ theory M x)
    (hi : lt i a.retained ∈ theory M x) :
    retainedRow a q i ∈ theory M x := by
  rw [retainedRow,combinedRow,all_iff g]
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_ap2,rem,subst_integerLift,subst_cell,
    subst_comboCoefficient,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro j hj
  change lt j a.extent ∈ theory M x at hj
  have ctx := prepend hq (prepend valid (prepend hi (prepend hj (by simp [Uses] : Uses (theory M x) []))))
  exact close (maximal M x) ctx (retained_combination a q i j (item ctx 0)
    (item ctx 1) (item ctx 2) (item ctx 3))

theorem retained_at_site (a : FamilyNetwork 1) (g : Generated M x)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x)) (H s i : PTm 1)
    (hs : lt s a.Q ∈ theory M x) (hi : lt i (a.family s).retained ∈ theory M x) :
    (a.retainedAt H s i ≐ a.expansionAt H s i) ∈ theory M x := by
  obtain ⟨valid,hm,hn⟩ := ok s hs
  have ctx := prepend hp (prepend hs (prepend valid (prepend hm (prepend hn
    (prepend hi (by simp [Uses] : Uses (theory M x) []))))))
  have hq := close (maximal M x) ctx (pw_one_le (le_trans Common.one_le_two (item ctx 0).andE₁) (succ H))
  have use := prepend (row_in_model _ g _ i hq valid hi) ctx
  exact close (maximal M x) use (a.site_change H s i (item use 1) (item use 2)
    (item use 3) (item use 4) (item use 5) (item use 6) (item use 0))

#print axioms row_in_model
#print axioms retained_at_site

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
