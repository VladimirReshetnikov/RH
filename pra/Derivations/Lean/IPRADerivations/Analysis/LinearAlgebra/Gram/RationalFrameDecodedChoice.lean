import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarActionLift

/-! # Read all integral representatives at the dimension of the common chart -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra
open RationalSplitColumn.FrameChoice (Data Lift comparison)
open RationalSplitColumn

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i k x G b n j f : PTm q}

open LeanProofs.IPRA.Foundations.BoundedSyntax (holdSecond onRows onRows_compare)
open FrameChoice (Ballot geometry ballotAt)


variable {D : Data q} {X Y : Lift q} {z a c r J : PTm q}
open FrameChoice (definite admissible reference)

open OrbitMap (coordinateData coordinateAction)
open FrameChoice (Representative imageChecks admissible_of_image)

variable {R : Coordinates q} {V : Representative q}

open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
variable {T : Chart q} {U : Representative (q+1)} {Δ : List (Fm PTm (q+1))}

def chartLift (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (K : PTm 2) (N x n : PTm q) :=
  C.rowLift (overRow (C.commonData T U K N x n)) U (Syn.shift n) (pairT (var 0) (Syn.shift x))

def chartInput (C : FrameLattices) (T : Chart q) (U : Representative (q+1)) (K : PTm 2) (N x n b j f : PTm q) :=
  C.chartEntry (overRow (C.commonData T U K N x n)) U (rowCoordinates T.coords)
    (Syn.shift T.conjugation) (Syn.shift n) (pairT (var 0) (Syn.shift x))
    (Syn.shift T.address) (Syn.shift b) (Syn.shift j) (Syn.shift f)

theorem frameSize_shared (n : PTm q)
    (same : Γ ⊢[PRAAx] OrbitMap.shared C.motion C.complement x z) :
    Γ ⊢[PRAAx] C.frameSize n z ≐ C.frameSize n x := by
  have deg := same.andE₁
  have dim := same.andE₂.andE₁
  simp only [frameSize]
  ipra_rw [deg,dim]

variable {D' : Data (q+1)} {R' : Coordinates (q+1)} {J' b' j' f' : PTm (q+1)}

theorem entry_size (ok : Δ ⊢[PRAAx] C.chartEntry D' U R' J' (Syn.shift n)
      (pairT (var 0) (Syn.shift x)) (Syn.shift z) b' j' f') :
    Δ ⊢[PRAAx] Syn.shift (C.frameSize n z) ≐
      C.frameSize (Syn.shift n) (pairT (var 0) (Syn.shift x)) := by
  have e := frameSize_shared (Syn.shift n) (C := C) (x := pairT (var 0) (Syn.shift x))
    (z := Syn.shift z) ok.andE₂.andE₂.andE₁
  simpa only [Syn.shift,frameSize,PTm.subst_add,PTm.subst_mul,subst_inst1] using e

theorem entry_integer (ok : Δ ⊢[PRAAx] C.chartEntry D' U R' J' (Syn.shift n)
      (pairT (var 0) (Syn.shift x)) (Syn.shift z) b' j' f') :
    Δ ⊢[PRAAx] integerMatrix U.matrix (Syn.shift (C.frameSize n z)) := by
  have e := entry_size ok
  ipra_rw [e] using [subst_integerMatrix]
  unfold chartEntry at ok
  ipra_rcases ok as ⟨_,_,_,_,_,_,_,img⟩
  exact img.andE₁.andE₂.andE₁

theorem chartSize (ok : Δ ⊢[PRAAx] C.chartInput T U K N x n b j f) :
    Δ ⊢[PRAAx] Syn.shift (C.frameSize n T.address) ≐
      C.frameSize (Syn.shift n) (pairT (var 0) (Syn.shift x)) := by
  unfold chartInput at ok
  exact entry_size ok

theorem chart_integer (ok : Δ ⊢[PRAAx] C.chartInput T U K N x n b j f) :
    Δ ⊢[PRAAx] integerMatrix U.matrix (Syn.shift (C.frameSize n T.address)) := by
  unfold chartInput at ok
  exact entry_integer ok

#print axioms entry_integer

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
