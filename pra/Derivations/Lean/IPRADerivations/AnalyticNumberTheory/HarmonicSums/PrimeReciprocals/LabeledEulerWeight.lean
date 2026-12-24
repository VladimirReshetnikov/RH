import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicLabelProduct
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ProgrammedEulerWeight

/-! # The weight bound for a list with labels and stopping stages

The action A reads a position and a column label. Its value gives
the row receiving the weight. The stopping stages and A determine
every matrix used in the determinant argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted)
open GeneratedModels (theory)
open HarmonicUpper (liveLabel unitRow labelProduct label_selection)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)
open RationalPermutationMatrix (fixesAll)
open RationalPermutationSum (permutes)
open RationalSumTable (labelTest)
open WeightedSelection (selected weight denominator)

structure labelAction (M : PRAModel) (x : M.V) (g W u stop : PTm 2) (A : PTm 3)
    (N J r E X : PTm 1) : Prop where
  range : ∀ l j, lt l E ∈ theory M x → lt j r ∈ theory M x →
    lt (inst3 A l j (var 0)) r ∈ theory M x
  unit : ∃ k, unitRow M x u stop A r E J k
  factors : ∀ t, lt t J ∈ theory M x → ∃ (p back f b : PTm 2) (z : PTm 1),
    permutes p back r z ∈ theory M x ∧
    labelProduct M x E r X t (succ (succ (inst2 g t (var 0)))) z u stop f b p A ∧
    (lt t N ∈ theory M x → selected M x W t (var 0) → fixesAll p r z ∈ theory M x)

theorem labelAction.weight_bound {M : PRAModel} {x : M.V} {g W u stop : PTm 2} {A : PTm 3}
    {N J r d L C Z : PTm 1} (cut : le N J ∈ theory M x) (hd : le d C ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (rank : le one r ∈ theory M x) (hz : le (num 3*C) Z ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let X := sieveCutoff r d L C Z
    labelAction M x g W u stop A N J r (C*X) X →
    (∀ t, lt t N ∈ theory M x →
      (Primes.prime (succ (succ (inst2 g t y))) ⋏
        le (succ (succ (inst2 g t y))) (pw two L)) ∈ theory M x) →
    (∀ t, lt t J ∈ theory M x → le (succ (succ (inst2 g t y))) X ∈ theory M x) →
    (∀ b, lt b X ∈ theory M x → le (count g J y b) d ∈ theory M x) →
    sorted M x u (C*X) →
    (∀ l, lt l (C*X) ∈ theory M x → le one (inst2 u l y) ∈ theory M x ∧
      lt l (C*inst2 u l y) ∈ theory M x) →
    prefixComparison M x u (labelTest stop A) r (C*X) Z →
    le (pw (weight g W N y) r) (coefficient d r Z * L * pw (denominator g N y) r) ∈ theory M x := by
  intro y X h small fit cap order bounds compare
  obtain ⟨k,unit⟩ := h.unit
  suffices program : sieveProgram M x g W u (labelTest stop A) N J r d L C Z X
      (liveLabel M x stop A) from program.weight_bound cut hd degree size rank hz
  refine ⟨small,fit,cap,order,bounds,label_selection _ _ _ _ _ _ _,compare,?_,unit.last⟩
  intro t ht
  obtain ⟨p,back,f,b,z,perm,product,fixed⟩ := h.factors t ht
  exact ⟨p,back,f,b,z,perm,product.matching_step perm h.range,fixed⟩

#print axioms labelAction.weight_bound

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
