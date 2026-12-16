import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameColors
import IPRADerivations.Foundations.FilteredEnumeration
import IPRADerivations.Core.SpecializeTactic

/-! # Read the mixed-radix frame key with variable bounds -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

open LeanProofs.IPRA.Foundations
open FrameList (capacity subst_capacity)

open FilteredEnumeration (rank)

namespace FrameColors

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameColors}
variable {N x b n j f i k a h : PTm q} {K : PTm 2}

def args (x b n j f : PTm q) := pairT x (pairT (pairT b n) (pairT j f))
def mask (K : PTm 2) : PTm 2 := inst2 K (var 0) (fstT (var 1))
def key (C : FrameColors) : PTm 2 :=
  let z := sndT (var 1)
  C.pack (var 0) (fstT (var 1)) (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (sndT (sndT z))

def valid (C : FrameColors) (K : PTm 2) (N x b n j f : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    C.fits (var 0) (Syn.shift x) (Syn.shift b) (Syn.shift n) (Syn.shift j) (Syn.shift f))

def isolated (C : FrameColors) (K : PTm 2) (N x i : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    C.same (Syn.shift i) (var 0) (Syn.shift x) ⟶ Syn.shift i ≐ var 0)

def separates (C : FrameColors) (K : PTm 2) (N x : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    C.isolated K (Syn.shift N) (Syn.shift x) (var 0))

ipra_subst args
ipra_subst valid [Syn.shift_subst,Syn.subst_shift,subst_fits]
ipra_subst isolated [Syn.shift_subst,Syn.subst_shift,subst_same]
ipra_subst separates [Syn.shift_subst,Syn.subst_shift,subst_isolated]

theorem mask_at (K : PTm 2) (i x b n j f : PTm q) :
    Γ ⊢[PRAAx] inst2 (mask K) i (args x b n j f) ≐ inst2 K i x := by
  unfold args
  ipra_eval [mask]
  exact congrInst2 K (.eqRefl i) (fst_pair _ _)

theorem key_at (C : FrameColors) (i x b n j f : PTm q) :
    Γ ⊢[PRAAx] inst2 C.key i (args x b n j f) ≐ C.pack i x b n j f := by
  unfold args
  ipra_eval [key,subst_pack]

theorem rank_mask (K : PTm 2) (N x b n j f : PTm q) :
    Γ ⊢[PRAAx] rank (mask K) N (args x b n j f) ≐ rank K N x := by
  apply sum_congr_bounded
  ipra_enter [_hi] using [subst_args]
  rw [BoundedReflection.inst2_sgB,BoundedReflection.inst2_sgB]
  ipra_rw [mask_at] using [Signum.sg]

theorem valid_at (ok : Γ ⊢[PRAAx] C.valid K N x b n j f)
    (hi : Γ ⊢[PRAAx] lt i N) (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] C.fits i x b n j f := by
  ipra_elim ok at i with [hi,on] using [valid,subst_fits]

theorem unique (sep : Γ ⊢[PRAAx] C.separates K N x)
    (hi : Γ ⊢[PRAAx] lt i N) (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (hk : Γ ⊢[PRAAx] lt k N) (yes : Γ ⊢[PRAAx] neg (inst2 K k x ≐ zero))
    (e : Γ ⊢[PRAAx] C.same i k x) : Γ ⊢[PRAAx] i ≐ k := by
  ipra_specialize sep at i as q with [hi,on] using [separates,subst_isolated]
  ipra_elim q at k with [hk,yes,e] using [isolated,subst_same]

#print axioms rank_mask
#print axioms unique

end FrameColors
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
