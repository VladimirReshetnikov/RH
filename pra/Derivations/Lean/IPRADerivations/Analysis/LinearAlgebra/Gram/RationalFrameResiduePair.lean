import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameResidueInput

/-! # Compare class representatives only after establishing an exact frame collision -/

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

open LeanProofs.IPRA.Foundations.BoundedSyntax (formula onRows_square)
variable {L : Lift (q+1)} {s : PTm (q+1)} {Δ : List (Fm PTm (q+2))}

def scoredBallot (C : FrameLattices) (D : Data q) (L : Lift (q+1)) (s : PTm (q+1))
    (K : PTm 2) (N x b n j f : PTm q) :=
  C.pairBallot (atScore (overPair D) (Syn.shift s)) L K N x b n j f

theorem separate_scored
    (l : Δ ⊢[PRAAx] Fm.shift (C.scoreInput D L s J n x z b j f))
    (r : Δ ⊢[PRAAx] (C.scoreInput D L s J n x z b j f).subst holdSecond)
    (eq : Δ ⊢[PRAAx] formula (C.pairCollision K N x b n j f) ⟶
      Syn.shift s ≐ Syn.subst holdSecond s)
    (rank : Δ ⊢[PRAAx] (C.scoredBallot D L s K N x b n j f).ranked
      (Syn.shift L.index) (Syn.subst holdSecond L.index) (var 1) (var 0)) :
    Δ ⊢[PRAAx] formula (C.pairCollision K N x b n j f) ⟶ var 1 ≐ var 0 := by
  let up := fun t : PTm q => Syn.shift (Syn.shift t)
  let a := pairT (C.words.anchor K (up N) (up x) (up b) (up n) (up j) (up f) (var 1)) (up x)
  let c := pairT (C.words.secondAnchor K (up N) (up x) (up b) (up n) (up j) (up f) (var 1)) (up x)
  refine .impI ?_
  have h : formula (C.pairCollision K N x b n j f) :: Δ ⊢[PRAAx]
      formula (C.pairCollision K N x b n j f) := Prf.hyp0
  have same := eq.wk.impE h
  have geom := geometry_of_single a c (scoreInput_left l.wk) (scoreInput_right same r.wk)
  have cmp := FrameChoice.comparison_of_ranked (m := var 1) (k := var 0) geom rank.wk
  exact (FrameChoice.separate cmp).impE h

#print axioms separate_scored

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
