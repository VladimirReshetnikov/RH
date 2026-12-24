import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPullbackMask
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicMaskedCells
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicSieveDeletion

/-! # Multiplying sizes and moving labels in a sieve step

The old and new masks are P and Q. A removed position has a preimage.
At a matched position its removal is equivalent to membership in the
source cell, with the inverse permutation applied to the row label. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open BinaryDamping (ordinary weights ordinary_at weights_at damped_congr row)
open GaussianRationalPermutationSum (range_at)
open RationalArgmin (rationalEq_congr)
open RationalMask (removed removed_at)
open RationalPartialReindex (matching pull_pick)
open RationalPermutationSum (permutes)

structure matched (M : PRAModel) (x : M.V) (r N X q z : PTm 1) (u back f g : PTm 2)
    (P Q : PTm 1 → PTm 1 → PTm 1 → Prop) : Prop where
  maps : matching M x f g N N (var 0)
  product : ∀ l, lt l N ∈ theory M x → lt (inst2 f l (var 0)) N ∈ theory M x →
    (inst2 u (inst2 f l (var 0)) (var 0) ≐ q * inst2 u l (var 0)) ∈ theory M x
  cut : ∀ l, lt l N ∈ theory M x → lt (inst2 f l (var 0)) N ∉ theory M x →
    le X (q * inst2 u l (var 0)) ∈ theory M x
  masks : ∀ i j l, lt i r ∈ theory M x → lt j r ∈ theory M x → lt l N ∈ theory M x →
    (Q i j l → P i j l) ∧
    (le N (inst2 g l (var 0)) ∈ theory M x → P i j l → Q i j l) ∧
    (lt (inst2 f l (var 0)) N ∈ theory M x →
      ((P i j (inst2 f l (var 0)) ∧ ¬ Q i j (inst2 f l (var 0))) ↔ P (inst2 back i z) j l))

theorem matched.step {M : PRAModel} {x : M.V} {S T r N m V q z : PTm 1}
    {p back u f g : PTm 2} {F G : PTm 1 → PTm 1 → PTm 2}
    {P Q : PTm 1 → PTm 1 → PTm 1 → Prop}
    (h : matched M x r N (pw two (m*V)) q z u back f g P Q)
    (perm : permutes p back r z ∈ theory M x)
    (size : ∀ l, lt l N ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (before : maskedCells M x S r N m V u F P) (after : maskedCells M x T r N m V u G Q) :
    sieveStep M x N m V q (ordinary u) (weights m V u) S T r p z := by
  apply sieveStep.of_deletion perm (before.lists size) (after.lists size) h.maps
  intro i j hi hj
  have source := ipra_fact [perm,hi] => range_at back r z i perm.andE₂.andE₁ hi
  have diff (l) (hl : lt l N ∈ theory M x) :=
    before.removal after hi hj hl (h.masks i j l hi hj hl).1
  refine ⟨removed (F i j) (G i j),?_,?_,?_⟩
  · intro l _
    rw [removed_at]
    ipra_derive []
    exact RationalMask.split _ _
  · intro l hl missing
    exact (diff l hl).2 fun d => d.2 ((h.masks i j l hi hj hl).2.1 missing d.1)
  · intro l hl
    have src := (before _ j source hj).2 l hl
    rw [weights_at] at src
    rw [ordinary_at,weights_at]
    refine row.of_mask (inside := lt (inst2 f l (var 0)) N ∈ theory M x)
      (size l hl) src (pull_pick fun hit => ?_) (fun _ => h.cut l hl)
    have image := diff _ hit
    have iff := (h.masks i j l hi hj hl).2.2 hit
    refine ⟨fun hp => ?_,fun off => image.2 (fun d => off (iff.mp d))⟩
    ipra_derive [a := image.1 (iff.mpr hp),e := h.product l hl hit]
    exact rationalEq_congr (.eqRefl _) (damped_congr _ _ e) a

#print axioms matched.step

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
