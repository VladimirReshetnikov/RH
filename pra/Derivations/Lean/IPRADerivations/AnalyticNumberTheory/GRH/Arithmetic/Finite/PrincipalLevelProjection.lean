import IPRADerivations.Algebra.QuadraticCoprime
import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.QuadraticPrincipalProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelOrder

/-! # Fourier selection at the computed principal level

The two prime selectors give a primitive norm witness. The progression
fixes the discriminant and ensures that the level is unramified. Both
inverses in the cyclic calculation therefore come from the selected data. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelOrder

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Analysis.FiniteFourier (squareLaw square_projection)
open PrincipalLevelComputedNorm (normData principalProduct)
open PrincipalLevelSplitRoot (formConstant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projection (f g r s : ZB) (d Q b W N x y t : PTm n) :=
  squareLaw f g r s (-ZT.ofNat (formConstant d)) (ZT.ofNat one)
    (piM d Q b W) (principalProduct d Q b W) N x y t

theorem selected_projection (f g r s : ZB) (d Q b W N x y t : PTm n)
    (data : Γ ⊢[PRAAx] normData d Q b W)
    (h4 : Γ ⊢[PRAAx] dvd ((two*two)*d) Q) (hd : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] projection f g r s d Q b W N x y t := by
  have pair := order_data d Q b W data h4 hd
  dsimp only at pair
  ipra_rcases pair as ⟨hp,hq,hlt,hm,_,hc,disc,hn⟩
  exact square_projection f g r s _ _ _ _ N x y t _ _ _ _ hm hn
    (QuadraticCoprime.bezout _ _ _ _ _ hp hq hlt hn) (QuadraticCoprime.inverse_negative _ _ _ disc hc)

theorem selected_projection_closed (f g r s : ZB) :
    let d : PTm 8 := var 0
    let Q : PTm 8 := var 1
    let b : PTm 8 := var 2
    let W : PTm 8 := var 3
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
      (normData d Q b W ⋏ dvd ((two*two)*d) Q ⋏ rem d (num 8) ≐ num 7 ⟶
        projection f g r s d Q b W (var 4) (var 5) (var 6) (var 7)) :=
  closeUniv 8 (.impI (selected_projection f g r s _ _ _ _ _ _ _ _
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))

#print axioms selected_projection
#print axioms selected_projection_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelOrder
