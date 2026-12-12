import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalOrthogonality
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalLift

/-! Exactness on the dual side: every vector annihilating v is
the image of an explicit lift under Bᵗ. Only the pivot coordinate
of the lift differs from the prescribed vector modulo p². -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalTranspose

open_ipra
open SpreadNeighborGenerator (payload position inside subst_payload subst_position)
open SpreadNeighborNormalMatrix (B vector vector_at)
open SpreadNeighborNormalAction (second_column)
open SpreadNeighborNormalOrthogonality (correction subst_correction divides)
open SpreadNeighborNormalPivot (pivot period positive subst_pivot)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborKernel (annihilates dot)
open SpreadNeighborRebase (image input image_at)
open SpreadNeighborReverse (subtract residual subtract_at subtract_dot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amount (v w : PTm 2) (p i x y : PTm n) :=
  SpreadNeighborIdeal.witness (pivot v p i x) (p*p) (correction v w p i x y)

ipra_subst amount [SpreadNeighborIdeal.subst_witness,subst_pivot,subst_correction]

theorem factor (v w : PTm 2) (p i x y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] annihilates v w p i x y) :
    Γ ⊢[PRAAx] correction v w p i x y ≐ period v p i x * amount v w p i x y :=
  SpreadNeighborIdeal.generate (Common.pos_of_two_le (two_square hp.andE₁)) (divides v w _ _ _ _ hp h)

theorem adjustment (v w : PTm 2) (p i x y t a : PTm n) (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    let z := payload p i x
    let j := position v p i x
    Γ ⊢[PRAAx] inst2 (image (B v) (subtract w)) t (input i z (residual p j a y)) ≐
      inst2 w t y + pred (p*p)*a*eqb j t + eqb j t *
        (correction v w p i x y + pred (p*p)*(a*pred (period v p i x))) := by
  intro z j
  refine (image_at _ _ _ _ _ _).eqTrans ((second_column v (subtract w) p i x t _ ht).eqTrans ?_)
  refine congrAdd (subtract_at w p j a y t) (congrMul (.eqRefl _) ?_)
  refine (subtract_dot (vector v) w p i j a z y (inside v p i x)).eqTrans ?_
  exact congrAdd (.eqRefl _) (congrMul (.eqRefl _) (congrMul (.eqRefl _)
    ((vector_at v p i x j).eqTrans (SpreadNeighborNormalRows.at_pivot v p i x))))

theorem preimage (v w : PTm 2) (p i x y t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] annihilates v w p i x y) (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    let z := payload p i x
    let b := residual p (position v p i x) (amount v w p i x y) y
    Γ ⊢[PRAAx] rem (inst2 (image (B v) (subtract w)) t (input i z b)) (p*p) ≐
      rem (inst2 w t y) (p*p) :=
  (congrAp2 remF (adjustment v w p i x y t _ ht) (.eqRefl _)).eqTrans
    (SpreadNeighborNormalLift.adjoint _ _ (Common.pos_of_two_le (two_square hp.andE₁))
      (positive v p i x hp.andE₁) (factor v w p i x y hp h))

#print axioms preimage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalTranspose
