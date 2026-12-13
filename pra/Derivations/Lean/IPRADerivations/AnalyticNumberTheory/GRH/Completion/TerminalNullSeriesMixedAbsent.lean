import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedNetwork

/-! A partner degree absent from the original array stays absent
under routing. No coefficient extraction from a power is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPolynomialProductGaussianEmbedding (contribution_inside)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside)
open TerminalJetExponential (starts_one starts_at power_starts multiply_zero_left multiply_zero_right)
open GaussianRationalFubini (column_body_at column_entry)
open Primes (prime)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def absentDegree (X h j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    entry (entry (Syn.shift X) (var 0)) (Syn.shift j) ≐ scalarZero)
ipra_subst absentDegree [Syn.subst_shift,Syn.shift_subst]

theorem absent_at (X h j i : PTm n)
    (a : Γ ⊢[PRAAx] absentDegree X h j) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (entry X i) j ≐ scalarZero := by
  ipra_elim a at i with [hi] using [absentDegree,subst_entry,subst_scalarZero]

theorem routed_absent (X Q c P B j : PTm n)
    (f : Γ ⊢[PRAAx] siteMap P B Q) (a : Γ ⊢[PRAAx] absentDegree X (Q*c) j) :
    Γ ⊢[PRAAx] absentDegree (routedSeries X Q c P) (Q*c) j := by
  unfold absentDegree
  ipra_enter [hi] with [f,a] using [subst_siteMap,subst_absentDegree,subst_routedSeries,subst_scalarZero,subst_entry]
  exact (entry_congr (routed_at (Syn.shift X) _ _ (Syn.shift P) _ hi) (.eqRefl _)).eqTrans
    (absent_at _ _ _ _ a (routed_index_lt _ _ _ _ _ f hi))

theorem absent_cell (p e N X Y h k d i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] le k N) (hd : Γ ⊢[PRAAx] le d k)
    (a : Γ ⊢[PRAAx] absentDegree Y h (monus k d)) :
    Γ ⊢[PRAAx] degreeCell p e N X Y k i d ≐ scalarZero := by
  have s := Common.lt_succ_of_le (le_trans (Common.monus_le_self k d) hk)
  exact (contribution_inside _ _ _ _ _ hd).eqTrans
    ((RationalAlgebra.multiply_congr (.eqRefl _) ((padded_inside _ _ _ s).eqTrans
      (absent_at _ _ _ _ a hi))).eqTrans (multiply_zero_right _))

#print axioms absent_at
#print axioms routed_absent
#print axioms absent_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
