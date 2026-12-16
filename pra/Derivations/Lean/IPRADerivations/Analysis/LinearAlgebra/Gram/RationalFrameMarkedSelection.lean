import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChartMarkCount

/-! # Recover the label bound and the six searches from one marked list -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra
open RationalSplitColumn
open FrameChoice (Representative)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i x b n j f g u m : PTm q}
variable {T : Chart q} {U : Representative (q+1)}

variable {G : PTm q}

def markedTests (C : FrameLattices) (g u m : PTm q) (T : Chart q) (U : Representative (q+1))
    (K : PTm 2) (N x G b n j f : PTm q) :=
  C.words.ranks K N x n ⋏ C.words.bounded K N x G b n f ⋏
    C.individualRows T U K N x b n j f ⋏ C.markedRows g u m T U K N x n ⋏
    C.orderedRows T U K N x b n j f

theorem keyed_of_markedTests
    (ok : Γ ⊢[PRAAx] C.markedTests g u m T U K N x G b n j f)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] lt m (C.chartCount T g u n) ⋏ C.keyedTests T U K N x G b n j f := by
  unfold markedTests at ok
  ipra_rcases ok as ⟨ranks,small,rows,marks,orders⟩
  exact .andI (markedRows_lt rows marks hi a) (.andI ranks (.andI small (keyed_of_marks rows marks orders)))

#print axioms keyed_of_markedTests

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
