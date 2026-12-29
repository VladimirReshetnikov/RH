import IPRADerivations.Foundations.BoundedClassIndices
import IPRADerivations.Combinatorics.FiniteRetraction

/-! # Quotient maps and sections for bounded equivalence relations

The quotient and its least-representative section read the same pair of
parameters. The section is an embedding even before verifying the laws. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E : PTm 3} {N z i j : PTm n}

def classMap (E : PTm 3) : PTm 2 :=
  index E (fstT (var 1)) (sndT (var 1)) (var 0)

def repMap (E : PTm 3) : PTm 2 :=
  rep E (fstT (var 1)) (sndT (var 1)) (var 0)

theorem classMap_at (E : PTm 3) (N z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (classMap E) i (pairT N z) ≐ index E N z i := by
  ipra_eval! [classMap,subst_index]

theorem repMap_at (E : PTm 3) (N z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (repMap E) j (pairT N z) ≐ rep E N z j := by
  ipra_eval! [repMap,subst_rep]

theorem class_section (E : PTm 3) (N z : PTm n) :
    Γ ⊢[PRAAx] embeds (repMap E) (classMap E) (size E N z) N (pairT N z) := by
  unfold embeds
  ipra_enter [hj] using [subst_size,subst_pairT]
  have r := rep_spec hj
  refine .andI (lt_congr (repMap_at E _ _ _).eqSymm (.eqRefl _) r.andE₁) ?_
  exact (congrInst2 (classMap E) (repMap_at E _ _ _) (.eqRefl _)).eqTrans
    ((classMap_at E _ _ _).eqTrans r.andE₂)

theorem class_bound (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 (classMap E) i (pairT N z)) (size E N z) :=
  lt_congr (classMap_at E N z i).eqSymm (.eqRefl _) (index_spec h hi).andE₂

theorem class_eq (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (e : Γ ⊢[PRAAx] inst3 E i j z ≐ zero) :
    Γ ⊢[PRAAx] inst2 (classMap E) i (pairT N z) ≐ inst2 (classMap E) j (pairT N z) :=
  (classMap_at E N z i).eqTrans ((index_eq h hi hj e).eqTrans (classMap_at E N z j).eqSymm)

theorem related_section (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst3 E i (inst2 (repMap E) (inst2 (classMap E) i (pairT N z)) (pairT N z)) z ≐ zero := by
  refine (congrInst3 E (.eqRefl _) ?_ (.eqRefl _)).eqTrans (related_rep h hi)
  exact (congrInst2 (repMap E) (classMap_at E N z i) (.eqRefl _)).eqTrans (repMap_at E N z _)

#print axioms classMap_at
#print axioms repMap_at
#print axioms class_section
#print axioms class_bound
#print axioms class_eq
#print axioms related_section

end LeanProofs.IPRA.Foundations.BoundedClasses
