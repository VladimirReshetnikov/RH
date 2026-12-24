import IPRADerivations.Foundations.GeneratedModels.SelectionMultiplicity
import IPRADerivations.Foundations.GeneratedModels.PrefixWeightExtension

/-! # A neutral position for excluded factors

A projection may return the target length for excluded source
rows. Extending the target by one unselected position allows even
an empty target and does not change its ratio. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)

variable {M : PRAModel} {x : M.V} {N I y z d : PTm 1} {U V W S g : PTm 2}

structure Projects (M : PRAModel) (x : M.V) (V W U S g : PTm 2) (I N d : PTm 1) : Prop where
  fit : ∀ i, lt i I ∈ theory M x → le (inst2 g i (var 0)) N ∈ theory M x
  rows : ∀ i, lt i I ∈ theory M x → selected M x W i (var 0) →
    let j := inst2 g i (var 0)
    lt j N ∈ theory M x ∧ selected M x S j (var 0) ∧
      (inst2 V i (var 0) ≐ inst2 U j (var 0)) ∈ theory M x
  cap : ∀ j, lt j N ∈ theory M x → selected M x S j (var 0) →
    le (count g I (var 0) j) d ∈ theory M x

theorem Projects.bound (p : Projects M x V W U S g I N d) :
    le (weight V W I (var 0) * pw (denominator U N (var 0)) d)
      (denominator V I (var 0) * pw (weight U S N (var 0)) d) ∈ theory M x := by
  have step := weight_power_le (M := M) (x := x) (V := V) (W := W) (U := U)
    (S := restrictTo N S) (g := g) (I := I) (N := succ N) (d := d) (z := var 0) (y := var 0)
    (fun i hi => ipra_fact [h := p.fit i hi] => Order.lt_succ_of_le h)
    (by
      intro i hi hit
      obtain ⟨fit,keep,size⟩ := p.rows i hi hit
      exact ⟨restrict_iff.mpr ⟨fit,keep⟩,size⟩)
    (by
      intro j _ hit
      obtain ⟨hj,keep⟩ := restrict_iff.mp hit
      exact p.cap j hj keep)
  have cut : le N (succ N) ∈ theory M x := by
    ipra_derive []
    exact le_succ_self _
  ipra_derive [step,eq := weight_restrict U S cut,pos := positive (D := M) (x := x) U (succ N) (var 0)]
  have power := (pw_mul_bases _ _ d).eqSymm.eqTrans
    ((congrAp2 powF (.eqRefl d) eq).eqTrans (pw_mul_bases _ _ d))
  apply Common.mul_cancel_le (pw_one_le pos d)
  ipra_le! with [step,power]

#print axioms Projects.bound

end LeanProofs.IPRA.Foundations.WeightedSelection
