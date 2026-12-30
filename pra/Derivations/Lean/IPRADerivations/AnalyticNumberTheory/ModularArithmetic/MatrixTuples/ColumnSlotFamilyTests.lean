import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotModelProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotKernelSections

/-! # One family of character tests for every mixed product

Quantify over the marked slot and its fixed prefix and suffix.
The test condition contains no exponents. For each product the
kernel test supplies its own admissible weight column. -/

set_option autoImplicit false
set_option maxHeartbeats 2080000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V c D E F : PTm 2}
  {q p d f a b B L m G A T B' L' h H A' S K x y z w u v j r t W : PTm n}

def testSuffixes (U V : PTm 2) (q p d f a b B L m B' L' h K x y j r : PTm n) :=
  let M := Tuple.total (Syn.shift q) (Syn.shift d) one
  let Z := Tuple.total (Syn.shift p) (Syn.shift d) (Syn.shift f)
  Fm.all (lt (var 0) (pw M (monus (Syn.shift f) (succ (Syn.shift j)))*Z) ⟶
    testsAt U V (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift a) (Syn.shift b) (Syn.shift B) (Syn.shift L) (Syn.shift m)
      (Syn.shift B') (Syn.shift L') (Syn.shift h) (Syn.shift K) (Syn.shift x) (Syn.shift y)
      (Syn.shift j) (Syn.shift r) (var 0))

def testSections (U V : PTm 2) (q p d f a b B L m B' L' h K x y j : PTm n) :=
  let M := Tuple.total (Syn.shift q) (Syn.shift d) one
  Fm.all (lt (var 0) (pw M (Syn.shift j)) ⟶
    testSuffixes U V (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift a) (Syn.shift b) (Syn.shift B) (Syn.shift L) (Syn.shift m)
      (Syn.shift B') (Syn.shift L') (Syn.shift h) (Syn.shift K) (Syn.shift x) (Syn.shift y)
      (Syn.shift j) (var 0))

def slotTests (U V : PTm 2) (q p d f a b B L m B' L' h K x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    testSections U V (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift a) (Syn.shift b) (Syn.shift B) (Syn.shift L) (Syn.shift m)
      (Syn.shift B') (Syn.shift L') (Syn.shift h) (Syn.shift K) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst testSuffixes [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_ap2,
  PTm.subst_monus,subst_testsAt]
ipra_subst testSections [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_ap2,subst_testSuffixes]
ipra_subst slotTests [Syn.shift_subst,Syn.subst_shift,subst_testSections]

theorem slotTests.atSection (test : Γ ⊢[PRAAx] slotTests U V q p d f a b B L m B' L' h K x y)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f)) :
    Γ ⊢[PRAAx] testsAt U V q p d f a b B L m B' L' h K x y j r t := by
  ipra_elim test at j with [hj] using [slotTests,subst_testSections]
    at r with [hr] using [testSections,Tuple.subst_total,subst_ap2,subst_testSuffixes]
    at t with [ht] using [testSuffixes,Tuple.subst_total,subst_ap2,PTm.subst_monus,subst_testsAt]

theorem slotTests.compare (k i o : PTm n)
    (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] slotModel U c D E F q p d f a B L m G A T K x z w u v)
    (l' : Γ ⊢[PRAAx] slotModel V c D E F q p d f b B' L' h H A' S K y z w u v)
    (test : Γ ⊢[PRAAx] slotTests U V q p d f a b B L m B' L' h K x y) :
    Γ ⊢[PRAAx] compareSlots q p d f a b
      (modelProduct q p d f a B L m G A T k i o) (modelProduct q p d f b B' L' h H A' S k i o) := by
  unfold compareSlots compareSections compareSuffixes
  ipra_enter [hj,hr,ht] with [hf,hp,l,l',test] using [subst_field,subst_slotModel,subst_slotTests,
    subst_slotComparison,subst_modelProduct,Tuple.subst_total,subst_ap2,PTm.subst_monus]
  exact slotComparison_of_models _ _ _ hf hp l l' hj hr ht (slotTests.atSection test hj hr ht)

#print axioms slotTests.atSection
#print axioms slotTests.compare

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
