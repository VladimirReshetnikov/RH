import ConciseIPRA.Interpretation
import IPRADerivations.Foundations.BoundedClassIndices

/-! # Equality tests for a finite quotient

Class numbers detect the original relation. On the chosen representatives
the relation reduces to equality of their class numbers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {E : PTm 3} {N z i j : PTm n}

theorem size_le (E : PTm 3) (N z : PTm n) : Γ ⊢[PRAAx] le (size E N z) N :=
  FilteredEnumerationCode.count_le (BoundedEnumeration.vb (test E)) N (pairT N z)

theorem index_iff (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] Fm.iff (index E N z i ≐ index E N z j) (inst3 E i j z ≐ zero) :=
  .iffI (.impI (related_of_index h.wk hi.wk hj.wk .hyp0))
    (.impI (index_eq h.wk hi.wk hj.wk .hyp0))

theorem rep_iff (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i (size E N z))
    (hj : Γ ⊢[PRAAx] lt j (size E N z)) :
    Γ ⊢[PRAAx] Fm.iff (inst3 E (rep E N z i) (rep E N z j) z ≐ zero) (i ≐ j) := by
  have l := rep_spec hi
  have r := rep_spec hj
  exact (index_iff h l.andE₁ r.andE₁).iffSymm.iffTrans (.eqIff l.andE₂ r.andE₂)

#print axioms size_le
#print axioms index_iff
#print axioms rep_iff

end LeanProofs.IPRA.Foundations.BoundedClasses
