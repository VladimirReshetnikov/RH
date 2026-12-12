import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFactorCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCompactShell

/-! Interpret the raw basis program as words of triangular
factors. This removes the chain tests on every raw slot and at
both representatives of each mark. The number of components is
chosen once per input and retained at every rank. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open SpreadNeighborBasisVolume (certificate subst_certificate certified chain subst_chain)
open SpreadNeighborMetricProgram.Chart (chains)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborTraceFamily (Family)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SpreadNeighborTraceFamily.Family

def compiled (Z : Family) : Family :=
  {Z with bases := certificate (inst2 Z.bases (var 0) (var 1)) (inst1 Z.size (var 1))}

theorem compiled_at (Z : Family) (t y : PTm n) :
    inst2 Z.compiled.bases t y = certificate (inst2 Z.bases t y) (inst1 Z.size y) := by
  change Syn.subst ![t,y] Z.compiled.bases = _
  simp only [compiled,subst_inst2,subst_certificate,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem compiled_chain (Z : Family) (t y : PTm n) :
    Γ ⊢[PRAAx] chain (inst2 Z.compiled.bases t y) (inst1 Z.size y) := by
  rw [compiled_at]
  exact certified _ _

theorem rank_chain (Z : Family) (t i x : PTm n) :
    Γ ⊢[PRAAx] chain (inst2 Z.compiled.bases t (pairT i x)) (Z.width x*i) := by
  ipra_rw [← Z.size_at i x] using [subst_chain]
  exact Z.compiled_chain _ _

end SpreadNeighborTraceFamily.Family

namespace SpreadNeighborRankWeights.Program

def channels (A : Program) : Program :=
  {A with params := {A.params with forms := succ (pred (inst1 A.params.forms (sndT (var 0))))}}

theorem channels_at (A : Program) (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 A.channels.params.forms (pairT i x) ≐ succ (pred (inst1 A.params.forms x)) := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT i x] A.channels.params.forms ≐ _
  simp only [channels,PTm.subst_succ,PTm.subst_pred,subst_inst1,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [snd_pair] using [subst_inst1]

theorem channels_positive (A : Program) (i x : PTm n) :
    Γ ⊢[PRAAx] lt zero (inst1 A.channels.params.forms (pairT i x)) :=
  lt_congr (.eqRefl _) (A.channels_at i x).eqSymm (Common.one_le_succ _)

theorem compiled_chains (A : Program) (Z : Family) (x : PTm n) :
    Γ ⊢[PRAAx] chains Z.compiled A.channels x := by
  ipra_enter [_hi] using [SpreadNeighborMetricProgram.Chart.subst_chainsAt,subst_inst1]
  refine .andI (channels_positive _ _ _) ?_
  ipra_enter [_ht] using [subst_chain,SpreadNeighborTraceFamily.Family.subst_width]
  exact Z.rank_chain _ _ _

#print axioms compiled_chains

end SpreadNeighborRankWeights.Program
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
