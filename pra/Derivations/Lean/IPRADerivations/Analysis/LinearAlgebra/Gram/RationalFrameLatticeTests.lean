import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLattices


/-! # Reduce frame separation to three lattice comparisons on retained terms -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalCosetCode (Family)
open FrameWords (index subst_index)

namespace FrameLattices

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i k x y z G b n j f : PTm q}

def comparisons (C : FrameLattices) (K : PTm 2) (N x n f i : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    C.identify (Syn.shift i) (var 0) (Syn.shift x) (Syn.shift n) (Syn.shift f))

def checks (C : FrameLattices) (K : PTm 2) (N x b n j f : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    C.regular (pairT (var 0) (Syn.shift x)) (Syn.shift b) (Syn.shift n) (Syn.shift j) (Syn.shift f) ⋏
    C.comparisons K (Syn.shift N) (Syn.shift x) (Syn.shift n) (Syn.shift f) (var 0))

def tests (C : FrameLattices) (K : PTm 2) (N x G b n j f : PTm q) :=
  C.words.ranks K N x n ⋏ C.words.bounded K N x G b n f ⋏ C.checks K N x b n j f

ipra_subst comparisons [Syn.shift_subst,Syn.subst_shift,subst_identify]
ipra_subst checks [Syn.shift_subst,Syn.subst_shift,subst_regular,subst_comparisons]
ipra_subst tests [FrameWords.subst_ranks,FrameWords.subst_bounded,subst_checks]

theorem separate (h : Γ ⊢[PRAAx] C.checks K N x b n j f) :
    Γ ⊢[PRAAx] C.words.separates K N x b n j f := by
  unfold FrameWords.separates
  ipra_enter [hi,on] with [h] using [FrameWords.subst_isolated,subst_checks]
  ipra_specialize h at (var 0) as a with [hi,on] using [checks,subst_regular,subst_comparisons]
  unfold FrameWords.isolated
  ipra_enter [hk,yes,e] with [h,a] using [FrameWords.subst_matchesFrame,
    subst_checks,subst_regular,subst_comparisons]
  ipra_specialize h at (var 0) as c with [hk,yes] using [checks,subst_regular,subst_comparisons]
  have cmp := a.andE₂
  ipra_specialize cmp at (var 0) as geom with [hk,yes] using [comparisons,subst_identify]
  exact unique a.andE₁ c.andE₁ geom e

theorem realize (h : Γ ⊢[PRAAx] C.tests K N x G b n j f) :
    Γ ⊢[PRAAx] C.words.realized K N x G b n j f :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ (separate h.andE₂.andE₂))

#print axioms separate
#print axioms realize

end FrameLattices
end LeanProofs.IPRA.Analysis.RationalLatticeBox
