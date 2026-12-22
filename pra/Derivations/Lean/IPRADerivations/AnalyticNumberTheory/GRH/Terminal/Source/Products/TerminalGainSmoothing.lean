import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGain

/-! The exact local gain kernel at the original two place weights
reduces to a clipped smoothing factor. Both weight choices retain
the common reciprocal denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainSmoothing

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalLocalPrimeGain (positivePart)
open PrimeRemainderPlaceWeights (placeCutoff placeWeight place_weight_bounds offWeight split_weight_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.AnalyticNumberTheory.FactorialExcess (kernel cleared zero_of_weight_order)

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
