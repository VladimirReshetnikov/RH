import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMatrixEquality

/-! In the Frobenius pairing, both left and right multiplication by
orthogonal projectors are self-adjoint. If P Y Q = Y Q, the two
mixed terms in the square of P Y - Y Q are both the captured mass. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectionPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadOrthogonalProjector (projector subst_projector adjoint subst_adjoint adjoint_at symmetric idempotent)
open SpreadMatrixTrace (tr subst_tr cyclic same row chain pre post flip trace_eq assoc reverse_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orthogonal (P M : PTm n) : Fm PTm n :=
  same (adjoint P M M) P M M ⋏ same (rightMap P P M M M) P M M

def pairing (A B M N : PTm n) := tr (rightMap (adjoint A M N) B N M N) N

ipra_subst pairing

theorem of_frame (F M k : PTm n)
    (hF : Γ ⊢[PRAAx] shape F M k) (hk : Γ ⊢[PRAAx] rank F M k ≐ k) :
    Γ ⊢[PRAAx] orthogonal (projector F M k) M := by
  unfold orthogonal same
  refine .andI ?_ ?_
  · ipra_enter [hi] with [hF,hk] using [subst_projector,subst_adjoint,subst_shape,subst_rank]
    unfold row
    ipra_enter [hj] with [hi,hF,hk] using [subst_projector,subst_adjoint,subst_shape,subst_rank]
    exact (adjoint_at _ _ _ _ _ hj hi).eqTrans (symmetric _ _ _ _ _ hF hk hj hi)
  · ipra_enter [hi] with [hF,hk] using [subst_projector,subst_rightMap,subst_shape,subst_rank]
    unfold row
    ipra_enter [hj] with [hi,hF,hk] using [subst_projector,subst_rightMap,subst_shape,subst_rank]
    exact idempotent _ _ _ _ _ hF hk hi hj

theorem left (P A B M N : PTm n) (hp : Γ ⊢[PRAAx] orthogonal P M) :
    Γ ⊢[PRAAx] pairing (rightMap P A M M N) B M N ≐ pairing A (rightMap P B M M N) M N := by
  have e := chain (reverse_product P A M M N) (pre (adjoint A M N) N hp.andE₁)
  exact trace_eq (chain (post B N e) (assoc _ _ _ _ _ _ _))

theorem right (Q A B M N : PTm n) (hq : Γ ⊢[PRAAx] orthogonal Q N) :
    Γ ⊢[PRAAx] pairing (rightMap A Q M N N) B M N ≐ pairing A (rightMap B Q M N N) M N := by
  have e := chain (reverse_product A Q M N N) (post (adjoint A M N) M hq.andE₁)
  exact (trace_eq (chain (post B N e) (assoc _ _ _ _ _ _ _))).eqTrans
    ((cyclic _ _ _ _).eqTrans (trace_eq (assoc _ _ _ _ _ _ _)))

theorem four (P Q Y M N : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q N)
    (fixed : Γ ⊢[PRAAx] same (rightMap P (rightMap Y Q M N N) M M N) (rightMap Y Q M N N) M N) :
    let A := rightMap P Y M M N
    let B := rightMap Y Q M N N
    Γ ⊢[PRAAx] (pairing A A M N ≐ pairing Y A M N) ⋏
      (pairing A B M N ≐ pairing Y B M N) ⋏ (pairing B A M N ≐ pairing Y B M N) ⋏
      (pairing B B M N ≐ pairing Y B M N) := by
  intro A B
  let R := adjoint Y M N
  have aa := chain (flip (assoc P P Y M M M N)) (post Y N hp.andE₂)
  have ba := chain (assoc P Y Q M M N N) fixed
  have bb := chain (assoc Y Q Q M N N N) (pre Y M hq.andE₂)
  exact .andI ((left P Y A M N hp).eqTrans (trace_eq (pre R N aa))) (.andI
    ((left P Y B M N hp).eqTrans (trace_eq (pre R N fixed))) (.andI
    ((right Q Y A M N hq).eqTrans (trace_eq (pre R N ba)))
    ((right Q Y B M N hq).eqTrans (trace_eq (pre R N bb)))))

#print axioms four
#print axioms of_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectionPairing
