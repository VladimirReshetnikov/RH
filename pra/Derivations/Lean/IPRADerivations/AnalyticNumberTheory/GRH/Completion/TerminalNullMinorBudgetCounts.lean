import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetCoverage

/-! Compute the network counts directly from the selectors. Every
height is counted with its actual multiplicity, including height zero. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSite (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def countEntry : PTm 3 :=
  let s := var 0
  let h := var 1
  multiplicity (entry (sndT (var 2)) s) (count (fstT (var 2)) s) h

def counts (D V Q N : PTm n) := table countEntry Q N (pairT D V)
ipra_subst counts

theorem counts_at (D V Q N s h : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] cell (counts D V Q N) s h ≐ multiplicity (entry V s) (count D s) h := by
  refine (table_lookup countEntry _ _ _ _ _ hs hh).eqTrans ?_
  ipra_eval [countEntry,subst_multiplicity,subst_entry,subst_count]

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def withCounts (V : PTm 1) : FamilyNetwork 1 :=
  {a with counts := counts a.records V a.Q a.N}

theorem computed_counts (V : PTm 1) : fitsCounts (withCounts a V) V (theory M x) := by
  intro s hs h hh
  have ctx := prepend hs (prepend hh (by simp [Uses] : Uses (theory M x) []))
  have e := counts_at a.records V a.Q a.N s h (item ctx 0) (item ctx 1)
  exact close (maximal M x) ctx (le_congr (.eqRefl _) e.eqSymm (le_refl _))

theorem counts_agree (V : PTm 1) (h : (a.counts ≐ counts a.records V a.Q a.N) ∈ theory M x) :
    fitsCounts a V (theory M x) := by
  intro s hs i hi
  have ctx := prepend h (prepend (computed_counts a V s hs i hi) (by simp [Uses] : Uses (theory M x) []))
  have e := entry_congr (entry_congr (item ctx 0) (.eqRefl s)) (.eqRefl i)
  exact close (maximal M x) ctx (le_congr (.eqRefl _) e.eqSymm (item ctx 1))

#print axioms counts_at
#print axioms computed_counts
#print axioms counts_agree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
