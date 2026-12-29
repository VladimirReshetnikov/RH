import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnShearExpansion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedGeneratorRows

/-! # Shear expansions for the regular-space generator tests

The common column is needed only for the finitely many products
used by the determinant test. The power test uses the original
metric before extension to the regular representation. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 36500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves.Presentation

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open Simultaneous (total subst_total)
open RationalInvariantSubspace (extension subst_extension)
open RationalMetricTraceInequalities (powerTest subst_powerTest)
open RationalProjectedEnergy.Regular

variable (u v : Presentation) {n : ℕ} {Γ : List (Fm PTm n)}
  {F H : PTm 2} {q p d f a b B L G K T r B' L' G' K' T' s i k : PTm n}

def generatorAt (F H : PTm 2) (q p d f a b B L G K T r B' L' G' K' T' s i : PTm n) :=
  let N := total q p d f
  let m := r+s
  u.products v F H q p d f
    (extension B L (powerTest G K r i) (a*N) r) (extension B L T (a*N) r)
    (extension B' L' (powerTest G' K' s i) (b*N) s) (extension B' L' T' (b*N) s)
    a b (succ (((m*m)*(m*m))*two)) (m*m)

def generators (F H : PTm 2) (q p d f a b B L G K T r B' L' G' K' T' s k : PTm n) :=
  Fm.all (le (var 0) (Syn.shift k) ⟶
    u.generatorAt v F H (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift a) (Syn.shift b) (Syn.shift B) (Syn.shift L) (Syn.shift G) (Syn.shift K)
      (Syn.shift T) (Syn.shift r) (Syn.shift B') (Syn.shift L') (Syn.shift G') (Syn.shift K')
      (Syn.shift T') (Syn.shift s) (var 0))

ipra_subst generatorAt [subst_products,subst_total,subst_extension,subst_powerTest,InductTactics.subst_two]
ipra_subst generators [Syn.shift_subst,Syn.subst_shift,subst_generatorAt]

theorem generator_rows_at (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] u.generatorAt v F H q p d f a b B L G K T r B' L' G' K' T' s i) :
    Γ ⊢[PRAAx] shiftedGeneratorAt q p d f (radicalGram q d) a b
      B L G K T r B' L' G' K' T' s i := by
  dsimp only [generatorAt] at h
  exact u.product_rows v hq hp h

theorem generator_rows (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] u.generators v F H q p d f a b B L G K T r B' L' G' K' T' s k) :
    Γ ⊢[PRAAx] shiftedGeneratorRows q p d f (radicalGram q d) a b
      B L G K T r B' L' G' K' T' s k := by
  unfold shiftedGeneratorRows
  ipra_enter [hi] with [hq,hp] using [subst_shiftedGeneratorAt,subst_radicalGram,InductTactics.subst_two]
  exact u.generator_rows_at v hq hp (h.allOpen.wk.impE hi)

#print axioms generator_rows_at
#print axioms generator_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves.Presentation
