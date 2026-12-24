import IPRADerivations.Foundations.BoundedClassIndices
import IPRADerivations.Foundations.GeneratedModels.BoundedInjections

/-! # Bounding a quotient by a separating label

A label may take several values on one class. It is enough that
different classes have disjoint labels, since we only read one
representative from each class. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
open GeneratedModels (theory injection_le)
open ModelCompleteness (PRAModel)

private def readRepresentative (E : PTm 3) (F : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  inst2 F (rep E (fstT a) (sndT a) (var 0)) (sndT (var 1))

private theorem read_at {n : ℕ} {Γ : List (Fm PTm n)} (E : PTm 3) (F : PTm 2) (N z y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (readRepresentative E F) i (pairT (pairT N z) y) ≐
      inst2 F (rep E N z i) y := by
  ipra_eval! [readRepresentative,subst_inst2,subst_rep]

variable {D : PRAModel} {x : D.V} {E : PTm 3} {N R z : PTm 1}

theorem size_le_of_labels (F : PTm 2) (y : PTm 1) (law : laws E N z ∈ theory D x)
    (range : ∀ i, lt i N ∈ theory D x → lt (inst2 F i y) R ∈ theory D x)
    (same : ∀ i j, lt i N ∈ theory D x → lt j N ∈ theory D x →
      (inst2 F i y ≐ inst2 F j y) ∈ theory D x → (inst3 E i j z ≐ zero) ∈ theory D x) :
    le (size E N z) R ∈ theory D x := by
  refine injection_le (readRepresentative E F) (pairT (pairT N z) y) ?_ ?_
  · intro i hi
    have ri := ipra_fact [hi] => (rep_spec hi).andE₁
    ipra_derive [bound := range _ ri]
    exact lt_congr (read_at E F N z y i).eqSymm (.eqRefl _) bound
  · intro i j hi hj eq
    have ri := ipra_fact [hi] => rep_spec hi
    have rj := ipra_fact [hj] => rep_spec hj
    have e : (inst2 F (rep E N z i) y ≐ inst2 F (rep E N z j) y) ∈ theory D x := by
      ipra_derive [eq]
      exact (read_at E F N z y i).eqSymm.eqTrans (eq.eqTrans (read_at E F N z y j))
    ipra_derive [law, ri, rj, related := same (rep E N z i) (rep E N z j) ri.1 rj.1 e]
    exact ri.andE₂.eqSymm.eqTrans ((index_eq law ri.andE₁ rj.andE₁ related).eqTrans rj.andE₂)

#print axioms size_le_of_labels

end LeanProofs.IPRA.Foundations.BoundedClasses
