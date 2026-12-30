import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTraceProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedGeneratorRows

/-! # Generator rows from finite trace approximations

At each degree symmetrize the power in its own metric before extending
to the regular space. The two selected dimensions determine the ranges
of product exponents for the trace tests. -/

set_option autoImplicit false
set_option maxHeartbeats 2180000
set_option maxRecDepth 35400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total subst_total)
open RationalInvariantSubspace (extension subst_extension)
open RationalMetricTraceInequalities (powerTest subst_powerTest)
open RationalProjectedEnergy.Regular (shiftedGeneratorRows subst_shiftedGeneratorAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2}
  {q p d f a b B L G K T r B' L' G' K' T' s i k : PTm n}

def traceGeneratorAt (F V H : PTm 2) (q p d f a b B L G K T r B' L' G' K' T' s i : PTm n) :=
  let N := total q p d f
  let m := r+s
  traceProducts F V H q p d f
    (extension B L (powerTest G K r i) (a*N) r) (extension B L T (a*N) r)
    (extension B' L' (powerTest G' K' s i) (b*N) s) (extension B' L' T' (b*N) s)
    a b (succ (((m*m)*(m*m))*two)) (m*m)

def traceGenerators (F V H : PTm 2) (q p d f a b B L G K T r B' L' G' K' T' s k : PTm n) :=
  Fm.all (le (var 0) (Syn.shift k) ⟶
    traceGeneratorAt F V H (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift a) (Syn.shift b) (Syn.shift B) (Syn.shift L) (Syn.shift G) (Syn.shift K) (Syn.shift T)
      (Syn.shift r) (Syn.shift B') (Syn.shift L') (Syn.shift G') (Syn.shift K') (Syn.shift T')
      (Syn.shift s) (var 0))

ipra_subst traceGeneratorAt [subst_traceProducts,subst_total,subst_extension,subst_powerTest,
  InductTactics.subst_two,subst_ap2]
ipra_subst traceGenerators [Syn.shift_subst,Syn.subst_shift,subst_traceGeneratorAt]

theorem traceGenerators_at
    (h : Γ ⊢[PRAAx] traceGenerators F V H q p d f a b B L G K T r B' L' G' K' T' s k)
    (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] traceGeneratorAt F V H q p d f a b B L G K T r B' L' G' K' T' s i := by
  ipra_elim h at i with [hi] using [traceGenerators,subst_traceGeneratorAt]

theorem traceGenerator_rows (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] traceGenerators F V H q p d f a b B L G K T r B' L' G' K' T' s k) :
    Γ ⊢[PRAAx] shiftedGeneratorRows q p d f (radicalGram q d) a b
      B L G K T r B' L' G' K' T' s k := by
  unfold shiftedGeneratorRows
  ipra_enter [hi] with [hq,hp] using [subst_field,subst_shiftedGeneratorAt,subst_radicalGram,
    InductTactics.subst_two]
  exact traceProduct_rows hq hp (h.allOpen.wk.impE hi)

#print axioms traceGenerators_at
#print axioms traceGenerator_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
