import IPRADerivations.Foundations.GeneratedModels.BoxDigitReader
import IPRADerivations.Foundations.GeneratedModels.BoxCodePair
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # Two fixed table bodies reading the projections of a word -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
variable {M : PRAModel} {x : M.V}

theorem boxSeed_read (V : PTm 2) (q b w j : PTm 1) :
    (inst2 (boxSeed V) j (boxData q b w (var 0)) ≐ inst2 V j (var 0)) ∈ theory M x :=
  of_derivation .nil (boxSeed_at V q b w _ j)

theorem leftDigits_read (q b w i j : PTm 1) :
    (inst3 leftDigits i j (boxData q b w (var 0)) ≐
      inst3 (digitBox q b (fstT w)) i j (var 0)) ∈ theory M x := by
  rw [digitBox_at]
  exact of_derivation .nil (leftDigits_at _ _ _ _ _ _)

theorem rightDigits_read (q b w i j : PTm 1) :
    (inst3 rightDigits i j (boxData q b w (var 0)) ≐
      inst3 (digitBox q b (sndT w)) i j (var 0)) ∈ theory M x := by
  rw [digitBox_at]
  exact of_derivation .nil (rightDigits_at _ _ _ _ _ _)

theorem boxPair_read {A B : PTm 3} {n q b : PTm 1}
    (hb : (b ≐ succ (pred b)) ∈ theory M x)
    (h : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
      lt (inst3 A i j (var 0)) b ∈ theory M x ∧ lt (inst3 B i j (var 0)) b ∈ theory M x)
    (i j : PTm 1) (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    let w := boxPairCode A B n q b (var 0)
    (inst3 (digitBox q b (fstT w)) i j (var 0) ≐ inst3 A i j (var 0)) ∈ theory M x ∧
    (inst3 (digitBox q b (sndT w)) i j (var 0) ≐ inst3 B i j (var 0)) ∈ theory M x := by
  obtain ⟨l,r⟩ := h i j hi hj
  constructor
  · ipra_derive [hb,hi,hj,l]
    exact digitBox_read A hb hi hj l (fst_pair _ _)
  · ipra_derive [hb,hi,hj,r]
    exact digitBox_read B hb hi hj r (snd_pair _ _)

#print axioms boxSeed_read
#print axioms leftDigits_read
#print axioms rightDigits_read
#print axioms boxPair_read

end LeanProofs.IPRA.Foundations.GeneratedModels
