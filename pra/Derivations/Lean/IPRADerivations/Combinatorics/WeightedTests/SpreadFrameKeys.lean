import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Combinatorics.WeightedTests.SpreadReferenceCounts
import IPRADerivations.Core.EvalTactics

/-! # Coordinates for a finite family over a reference table

Record a projection, a mark and two frame numbers. The permitted
frame size varies with the label of the row. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

structure FrameCode where
  project : PTm 2
  mark : PTm 2
  first : PTm 2
  second : PTm 2

namespace FrameCode

variable {n : ℕ} {Γ : List (Fm PTm n)} {C : FrameCode}
variable {N M x y i j h R U b r f : PTm n}
variable {tag d : PTm 2} {S : Reference}

def key (C : FrameCode) := pairT C.mark (pairT C.first (pairT C.second C.project))

def separates (C : FrameCode) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      inst2 C.key (var 1) (Syn.shift (Syn.shift x)) ≐
        inst2 C.key (var 0) (Syn.shift (Syn.shift x)) ⟶ var 1 ≐ var 0))

def fits (C : FrameCode) (i x R U : PTm n) :=
  lt (inst2 C.mark i x) R ⋏ lt (inst2 C.first i x) U ⋏ lt (inst2 C.second i x) U

def ranges (C : FrameCode) (tag : PTm 2) (N x R b r f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    C.fits (var 0) (Syn.shift x) (Syn.shift R)
      (pw (Syn.shift b) (frameExponent (Syn.shift r) (inst2 tag (var 0) (Syn.shift x)) (Syn.shift f))))

ipra_subst separates [Syn.shift_subst,Syn.subst_shift]
ipra_subst fits
ipra_subst ranges [Syn.shift_subst,Syn.subst_shift,subst_fits,frameExponent]

theorem key_at (C : FrameCode) (i x : PTm n) :
    inst2 C.key i x = pairT (inst2 C.mark i x)
      (pairT (inst2 C.first i x) (pairT (inst2 C.second i x) (inst2 C.project i x))) := by
  simp only [key,inst2,subst_pairT]

theorem equal_parts (eq : Γ ⊢[PRAAx] inst2 C.key i x ≐ inst2 C.key j x) :
    Γ ⊢[PRAAx] inst2 C.mark i x ≐ inst2 C.mark j x ⋏ inst2 C.first i x ≐ inst2 C.first j x ⋏
      inst2 C.second i x ≐ inst2 C.second j x ⋏ inst2 C.project i x ≐ inst2 C.project j x := by
  rw [key_at,key_at] at eq
  have a := (snd_pair _ _).eqSymm.eqTrans eq.sndE
  have b := (snd_pair _ _).eqSymm.eqTrans a.sndE
  exact .andI ((fst_pair _ _).eqSymm.eqTrans eq.fstE)
    (.andI ((fst_pair _ _).eqSymm.eqTrans a.fstE)
      (.andI ((fst_pair _ _).eqSymm.eqTrans b.fstE) ((snd_pair _ _).eqSymm.eqTrans b.sndE)))

theorem unique (sep : Γ ⊢[PRAAx] C.separates N x)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (eq : Γ ⊢[PRAAx] inst2 C.key i x ≐ inst2 C.key j x) : Γ ⊢[PRAAx] i ≐ j := by
  ipra_specialize sep at i as u with [hi] using [separates,Syn.subst_shift,Syn.shift_subst]
  have cancel (a : PTm n) : Syn.subst (Syn.inst j) (Syn.subst (fun i => var i.succ) a) = a :=
    Syn.subst_inst_shift j a
  ipra_elim u at j with [hj,eq] using [cancel]

theorem fits_at (ran : Γ ⊢[PRAAx] C.ranges tag N x R b r f) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] C.fits i x R (pw b (frameExponent r (inst2 tag i x) f)) := by
  ipra_elim ran at i with [hi] using [ranges,subst_fits,frameExponent]

#print axioms equal_parts
#print axioms unique
#print axioms fits_at

end FrameCode
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
