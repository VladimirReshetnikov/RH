import IPRADerivations.Combinatorics.WeightedTests.MatrixFirstLine
import IPRADerivations.Foundations.BoundedReflection

/-! # Check the inverse image of the first line at all places

Read the proposed scalar from coordinate zero of the inverse image.
A bounded product checks the reconstructed vector at every place. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots.LineFilter

open_ipra
open ResiduePivot (scaled subst_scaled digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_intro all_elim all_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {inv A L : PTm 2} {q d f u z g j i x G R : PTm n}

def pull (inv A : PTm 2) (q d u j z g : PTm n) :=
  valAt A q d (inst2 inv zero (pairT g u)) j (space q d z) one

def rebuild (q d v : PTm n) := scaled q d one (digit q v zero)

def atSlot (inv A : PTm 2) (q d u j z g : PTm n) :=
  let v := pull inv A q d u j z g
  v ≐ rebuild q d v

def tests (inv A : PTm 2) (q d f u z g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ atSlot inv A (Syn.shift q) (Syn.shift d)
    (Syn.shift u) (var 0) (Syn.shift z) (Syn.shift g))

ipra_subst pull [subst_valAt,subst_inst2,subst_space]
ipra_subst rebuild [subst_scaled,subst_digit]
ipra_subst atSlot [subst_pull,subst_rebuild]
ipra_subst tests [Syn.shift_subst,Syn.subst_shift,subst_atSlot]

theorem inverse_of_slot (h : Γ ⊢[PRAAx] atSlot inv A q d u j z g) :
    Γ ⊢[PRAAx] inverseLine inv A q d u j (space q d z) g := by
  refine .exI (digit q (pull inv A q d u j z g) zero) ?_
  simp only [Fm.subst_eq,subst_valAt,subst_inst2,subst_pairT,subst_scaled,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,PTm.subst_zero,PTm.subst_succ,one]
  exact h

private def params (q d u z g : PTm n) := pairT (pairT q d) (pairT (pairT u z) g)
ipra_subst params

private def checkSlot (inv A : PTm 2) : PTm 2 :=
  let q := fstT (fstT (var 1))
  let d := sndT (fstT (var 1))
  let uz := fstT (sndT (var 1))
  let g := sndT (sndT (var 1))
  let v := pull inv A q d (fstT uz) (var 0) (sndT uz) g
  eqb v (rebuild q d v)

private theorem checkSlot_at (inv A : PTm 2) (q d u j z g : PTm n) :
    let v := pull inv A q d u j z g
    Γ ⊢[PRAAx] inst2 (checkSlot inv A) j (params q d u z g) ≐ eqb v (rebuild q d v) := by
  intro v
  unfold v
  ipra_eval [checkSlot,params,subst_eqb,subst_pull,subst_rebuild]

def passes (inv A : PTm 2) (q d f u z g : PTm n) :=
  allB (checkSlot inv A) f (params q d u z g)

ipra_subst passes [allB,subst_params]

theorem passes_cases (inv A : PTm 2) (q d f u z g : PTm n) :
    Γ ⊢[PRAAx] (passes inv A q d f u z g ≐ zero) ⋎ (passes inv A q d f u z g ≐ one) :=
  all_cases _ _ _

theorem inverse_of_pass (pass : Γ ⊢[PRAAx] passes inv A q d f u z g ≐ one)
    (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] inverseLine inv A q d u j (space q d z) g := by
  have hit := all_elim (checkSlot inv A) pass hj
  let v := pull inv A q d u j z g
  refine inverse_of_slot (.orE (eq_or_ne v (rebuild q d v)) .hyp0 ?_)
  exact .botE _ (hit.wk.impE ((checkSlot_at _ _ _ _ _ _ _ _).eqTrans (eqb_of_ne .hyp0)))

theorem passes_of_tests (h : Γ ⊢[PRAAx] tests inv A q d f u z g) :
    Γ ⊢[PRAAx] passes inv A q d f u z g ≐ one := by
  have slots := h.allOpen
  refine all_intro (checkSlot inv A) ?_
  ipra_enter [hj] using [subst_params,subst_inst2]
  have e := (checkSlot_at _ _ _ _ _ _ _ _).eqTrans (eqb_of_eq (slots.wk.impE hj))
  exact .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

#print axioms inverse_of_pass
#print axioms passes_of_tests

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots.LineFilter
