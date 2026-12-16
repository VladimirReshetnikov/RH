import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLatticeTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChoiceCollision

/-! # Frame separation from the individual lifts and order tests -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra
open RationalSplitColumn.FrameChoice (Data Lift comparison)
open RationalSplitColumn

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i k x G b n j f : PTm q}

def selected (C : FrameLattices) (D : Data q) (X Y : Lift q) (i k x a c n : PTm q) :=
  comparison D X Y C.closing C.motion C.lift C.padding C.complement C.isotropic
    n (pairT i x) (pairT k x) (pairT a x) (pairT c x) i k

theorem separated_of_selected {D : Data q} {X Y : Lift q} {a c : PTm q}
    (ok : Γ ⊢[PRAAx] C.selected D X Y i k x a c n) :
    Γ ⊢[PRAAx] C.separated i k x a c n :=
  FrameChoice.separate ok

def selectedRow (C : FrameLattices) (D : Data (q+1)) (X Y : Lift (q+1))
    (K : PTm 2) (N x b n j f i : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    C.selected D X Y (Syn.shift i) (var 0) (Syn.shift x)
      (C.words.anchor K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
        (Syn.shift j) (Syn.shift f) (Syn.shift i))
      (C.words.secondAnchor K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
        (Syn.shift j) (Syn.shift f) (Syn.shift i)) (Syn.shift n))

theorem comparisons_of_selected {D : Data (q+1)} {X Y : Lift (q+1)}
    (ok : Γ ⊢[PRAAx] C.selectedRow D X Y K N x b n j f i) :
    Γ ⊢[PRAAx] C.comparisons K N x b n j f i := by
  refine .allI (.impI (.impI ?_))
  exact separated_of_selected ((ok.allOpen.wk.impE Prf.hyp0).wk.impE Prf.hyp0)

def selectedChecks (C : FrameLattices) (D : Data (q+2)) (X Y : Lift (q+2)) (K : PTm 2) (N x b n j f : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    C.ready (pairT (var 0) (Syn.shift x)) (Syn.shift b) (Syn.shift n) (Syn.shift j) (Syn.shift f) ⋏
    C.coordinatesAt K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
      (Syn.shift j) (Syn.shift f) (var 0) ⋏
    C.selectedRow D X Y K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
      (Syn.shift j) (Syn.shift f) (var 0))

def selectedTests (C : FrameLattices) (D : Data (q+2)) (X Y : Lift (q+2)) (K : PTm 2) (N x G b n j f : PTm q) :=
  C.words.ranks K N x n ⋏ C.words.bounded K N x G b n f ⋏ C.selectedChecks D X Y K N x b n j f

theorem tests_of_selected {D : Data (q+2)} {X Y : Lift (q+2)}
    (ok : Γ ⊢[PRAAx] C.selectedTests D X Y K N x G b n j f) :
    Γ ⊢[PRAAx] C.tests K N x G b n j f := by
  refine .andI ok.andE₁ (.andI ok.andE₂.andE₁ (.allI (.impI (.impI ?_))))
  have h := ((ok.andE₂.andE₂.allOpen.wk.impE Prf.hyp0).wk.impE Prf.hyp0)
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (comparisons_of_selected h.andE₂.andE₂))

#print axioms tests_of_selected
#print axioms separated_of_selected
#print axioms comparisons_of_selected

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
