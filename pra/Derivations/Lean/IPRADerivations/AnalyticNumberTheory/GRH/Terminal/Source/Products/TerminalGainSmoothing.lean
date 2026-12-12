import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGain

/-! The exact local gain kernel at the original two place weights
reduces to a clipped smoothing factor. Both weight choices retain
the common reciprocal denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainSmoothing

open_ipra
open LeanProofs.IPRA.Analysis.LogisticName (monus_scale)
open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalLocalPrimeGain (positivePart zero_at_cutoff)
open PrimeRemainderPlaceWeights (placeCutoff placeWeight place_weight_bounds offWeight split_weight_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernel (q C D F : PTm n) := monus (C*quo F q) (D*F)

/-- Clear a ratio of the original order to the partner weight. -/
theorem cleared (p e Y W C D F : PTm n) (ratio : Γ ⊢[PRAAx] D*Y ≐ C*W) :
    Γ ⊢[PRAAx] D*positivePart p e Y W F ≐ W*kernel (pw p e) C D F := by
  let u := quo F (pw p e)
  have numerator : Γ ⊢[PRAAx] D*(u*Y) ≐ W*(C*u) :=
    (by ipra_ring : Γ ⊢[PRAAx] D*(u*Y) ≐ u*(D*Y)).eqTrans
      ((congrMul (.eqRefl u) ratio).eqTrans (by ipra_ring))
  have denominator : Γ ⊢[PRAAx] D*(F*W) ≐ W*(D*F) := by ipra_ring
  unfold positivePart kernel
  exact (monus_scale (u*Y) (F*W) D).eqSymm.eqTrans
    ((congrMonus numerator denominator).eqTrans (monus_scale (C*u) (D*F) W))

/-- The class-one family's original argument is the common long order.
The partner's selected weight gives the near or far smoothing cutoff. -/
theorem class_one (p e member Q x N b : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let W := placeWeight member x N b
    let C := placeCutoff member x N
    Γ ⊢[PRAAx] positivePart p e (x*b) W (fact N) ≐ W*kernel (pw p e) C one (fact N) := by
  intro W C
  have ratio := (one_mul (x*b)).eqTrans (place_weight_bounds member Q x N b hQ hx hN hb div).andE₂.andE₂.andE₂.eqSymm
  exact (one_mul _).eqSymm.eqTrans (cleared p e (x*b) W C one (fact N) ratio)

/-- If a source place has at most its partner's weight, its full-place
row contributes zero. -/
theorem zero_of_weight_order (p e Y W F : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (order : Γ ⊢[PRAAx] le Y W) :
    Γ ⊢[PRAAx] positivePart p e Y W F ≐ zero :=
  zero_at_cutoff p e Y W F one hp (pw_one_le hp e)
    (le_congr (.eqRefl _) (one_mul W).eqSymm order)

/-- The high source weight and low partner weight leave the cutoff
ratio far/near in the full-place family. -/
theorem full_live (p e Q x N b : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let W := offWeight x N b
    Γ ⊢[PRAAx] x*positivePart p e b W (fact N) ≐ W*kernel (pw p e) N x (fact N) := by
  intro W
  exact cleared p e b W N x (fact N) (split_weight_bounds Q x N b hQ hx hN hb div).andE₂.andE₂.andE₂.andE₂.eqSymm

#print axioms class_one
#print axioms full_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainSmoothing
