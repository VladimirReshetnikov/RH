import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleDomain

/-! Test a multiplier on the original coefficient list. One
nonzero entry within the degree bound survives normalization
and the conversion to a column. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalGaussianEmbedding (embed embed_congr embed_recode)
open TerminalLatticeCyclic (normalized normalized_at)
open TerminalCrossScalar (rows)
open TerminalQuotientKernel (zeroAt at_cell)
open GaussianRationalHorner (evaluate qzero)
open RationalMonicScalarRemainderSpecialization (scalarRows)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def witness (P m i : PTm n) := lt i m ⋏ neg (embed (entry P i) ≐ qzero)

theorem coefficient_detects (P m i : PTm n) (h : Γ ⊢[PRAAx] witness P m i) :
    Γ ⊢[PRAAx] neg (zeroAt (rows (normalized P m) m) m) := by
  unfold witness at h
  ipra_rcases h as ⟨hi,nz⟩
  have e := (embed_congr ((TerminalLatticeSource.singleton (normalized P m) m i hi).eqTrans
    (normalized_at P m i hi))).eqTrans (embed_recode _)
  exact .impI (nz.wk.impE (e.eqSymm.wk.eqTrans (at_cell _ _ _ Prf.hyp0 hi.wk)))

theorem value_detects (G m z : PTm n)
    (h : Γ ⊢[PRAAx] neg (evaluate (scalarRows G m) z ≐ qzero)) :
    Γ ⊢[PRAAx] neg (zeroAt G m) :=
  .impI (h.wk.impE (evaluation_zero G m z Prf.hyp0))

#print axioms coefficient_detects
#print axioms value_detects

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
