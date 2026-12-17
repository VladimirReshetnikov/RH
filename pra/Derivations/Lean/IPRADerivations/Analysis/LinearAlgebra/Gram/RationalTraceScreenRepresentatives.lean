import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenRepresentative

/-! # Supply an integral representative only at enabled outputs -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L R mask : PTm 2} {b : EntryCongruence 2}
variable {M s v g t f N q p i : PTm n}

def coverage (L R : PTm 2) (b : EntryCongruence 2) (s g t f N q p i : PTm n) :=
  let get := fun U => inst2 U i s
  representative (get L) (get R) (get b.top) (get b.combination) (get b.quotient) g t f N q p

def representatives (L R mask : PTm 2) (b : EntryCongruence 2) (M s v g t f N q p : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ neg (inst2 mask (var 0) (Syn.shift v) ≐ zero) ⟶
    coverage L R b (Syn.shift s) (Syn.shift g) (Syn.shift t) (Syn.shift f)
      (Syn.shift N) (Syn.shift q) (Syn.shift p) (var 0))

ipra_subst coverage [subst_representative,subst_inst2]
ipra_subst representatives [neg,Syn.subst_shift,Syn.shift_subst,subst_coverage]

theorem covered (reps : Γ ⊢[PRAAx] representatives L R mask b M s v g t f N q p)
    (hi : Γ ⊢[PRAAx] lt i M) (on : Γ ⊢[PRAAx] neg (inst2 mask i v ≐ zero)) :
    Γ ⊢[PRAAx] coverage L R b s g t f N q p i := by
  ipra_elim reps at i with [hi,on] using [representatives,neg,subst_coverage,subst_inst2]

#print axioms subst_representatives
#print axioms covered

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
