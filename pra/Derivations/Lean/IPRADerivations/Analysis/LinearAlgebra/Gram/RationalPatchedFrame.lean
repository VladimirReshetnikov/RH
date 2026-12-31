import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalInversePatch

/-! # Patching local inverse columns uniformly in the frame index -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def payload (U h D x : PTm n) := pairT U (pairT h (pairT D x))

ipra_subst payload

def readRow (Y : PTm 2) : PTm 2 :=
  inst2 Y (var 0) (sndT (sndT (sndT (var 1))))

theorem read_row (Y : PTm 2) (i U h D x : PTm n) :
    Γ ⊢[PRAAx] inst2 (readRow Y) i (payload U h D x) ≐ inst2 Y i x := by
  ipra_eval! [readRow,payload,subst_inst2]

/-- The local program keeps the full indexed payload, while the frame reader
extracts its original parameter. -/
def patchProgram (Y L : PTm 2) : PTm 2 :=
  let t := var 1
  let u := sndT t
  patchedColumn L (inst2 (readRow Y) (fstT t) u) (fstT u) (fstT (sndT u))
    (fstT (sndT (sndT u))) t (var 0)

theorem patched_program (Y L : PTm 2) (i U h D x : PTm n) :
    Γ ⊢[PRAAx] patched L (patchProgram Y L) (inst2 (readRow Y) i (payload U h D x))
      U h D (pairT i (payload U h D x)) := by
  unfold patched
  ipra_enter [hs] using [subst_inst2,subst_payload,subst_pairT]
  ipra_eval! [patchProgram,payload,subst_patchedColumn,subst_inst2]
  ipra_rw [read_row Y (Syn.shift i) (Syn.shift U) (Syn.shift h) (Syn.shift D) (Syn.shift x)]
    using [subst_patchedColumn,subst_inst2,subst_payload]

#print axioms subst_payload
#print axioms read_row
#print axioms patched_program

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
