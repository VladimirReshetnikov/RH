import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleRecord

/-! Code every sample by the same expression in its sample index
and the original variable. The prefactor, gamma inputs, xi weights
and unit quotients can all vary over the samples. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleProgram (p V D I : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2)
    (J : PTm 1) (B : PTm 2) (m R k r H G Z C : PTm 1) (U : PTm 2) :=
  sampleRecords (Syn.shift p) (Syn.shift V) (Syn.shift D) (Syn.shift I) W
    (Syn.shift N) A (Syn.shift J) B (Syn.shift m) (Syn.shift R) (Syn.shift k)
    (Syn.shift r) (Syn.shift H) (Syn.shift G) (Syn.shift Z) (Syn.shift C) U

theorem sample_program_at (p V D I : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2)
    (J : PTm 1) (B : PTm 2) (m R k r H G Z C : PTm 1) (U : PTm 2) (i : PTm 1) :
    inst2 (sampleProgram p V D I W N A J B m R k r H G Z C U) i (var 0) =
      sampleRecords p V D I (inst2 W i (var 0)) N (inst2 A i (var 0)) J (inst2 B i (var 0))
        m R k r H G Z C (inst2 U i (var 0)) := by
  simp only [sampleProgram,inst2,subst_sampleRecords,sample_read_shift]

def sampleSeries (p D I : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2)
    (J : PTm 1) (B : PTm 2) (m k r H : PTm 1) :=
  TerminalJetExponential.series (Syn.shift p) (Syn.shift D) (Syn.shift I) W
    (xiTable (Syn.shift p) (Syn.shift N) A (Syn.shift J) B (Syn.shift m))
    (Syn.shift N) (Syn.shift k) (Syn.shift r) (Syn.shift H)

theorem sample_series_at (p D I : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2)
    (J : PTm 1) (B : PTm 2) (m k r H i : PTm 1) :
    inst2 (sampleSeries p D I W N A J B m k r H) i (var 0) =
      TerminalJetExponential.series p D I (inst2 W i (var 0))
        (xiTable p N (inst2 A i (var 0)) J (inst2 B i (var 0)) m) N k r H := by
  simp only [sampleSeries,inst2,TerminalJetExponential.subst_series,subst_xiTable,sample_read_shift]

#print axioms sample_program_at
#print axioms sample_series_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
