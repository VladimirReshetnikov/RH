import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotFamilyTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedGeneratorRows

/-! # Generator rows from one pair of selected action families

The transition data and the character comparisons are fixed before
the degree and the two exponents are introduced. -/

set_option autoImplicit false
set_option maxHeartbeats 2390000
set_option maxRecDepth 37100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalProjectedEnergy.Regular (shiftedProductRows shiftedProductAt subst_shiftedRows
  shiftedGeneratorAt subst_shiftedGeneratorAt shiftedGeneratorRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V c D E F : PTm 2}
  {q p d f a b B L m G A T B' L' h H A' S K x y z w u v j r t W : PTm n}

theorem slotTests.products (k : PTm n)
    (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] slotModel U c D E F q p d f a B L m G A T K x z w u v)
    (l' : Γ ⊢[PRAAx] slotModel V c D E F q p d f b B' L' h H A' S K y z w u v)
    (test : Γ ⊢[PRAAx] slotTests U V q p d f a b B L m B' L' h K x y) :
    Γ ⊢[PRAAx] shiftedGeneratorAt q p d f (radicalGram q d) a b
      B L G A T m B' L' H A' S h k := by
  dsimp only [shiftedGeneratorAt,shiftedProductRows,shiftedProductAt]
  ipra_enter [_hi,_ho] with [hf,hp,l,l',test] using [subst_field,subst_slotModel,subst_slotTests,
    subst_shiftedRows,subst_radicalGram,RationalInvariantSubspace.subst_extension,
    RationalMetricTraceInequalities.subst_powerTest,Simultaneous.subst_total,InductTactics.subst_two]
  ipra_scope [i,o] _ _ shifting [k]
  exact compareSlots_rows hf.andE₁ hp (slotTests.compare k' i o hf hp l l' test)

theorem slotTests.generatorRows (k : PTm n)
    (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] slotModel U c D E F q p d f a B L m G A T K x z w u v)
    (l' : Γ ⊢[PRAAx] slotModel V c D E F q p d f b B' L' h H A' S K y z w u v)
    (test : Γ ⊢[PRAAx] slotTests U V q p d f a b B L m B' L' h K x y) :
    Γ ⊢[PRAAx] shiftedGeneratorRows q p d f (radicalGram q d) a b
      B L G A T m B' L' H A' S h k := by
  unfold shiftedGeneratorRows
  ipra_enter [_hk] with [hf,hp,l,l',test] using [subst_field,subst_slotModel,subst_slotTests,
    subst_shiftedGeneratorAt,subst_radicalGram]
  exact slotTests.products (var 0) hf hp l l' test

#print axioms slotTests.products
#print axioms slotTests.generatorRows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
