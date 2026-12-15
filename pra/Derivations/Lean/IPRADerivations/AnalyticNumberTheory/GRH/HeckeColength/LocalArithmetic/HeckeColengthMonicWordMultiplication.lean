import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensor
import IPRADerivations.Algebra.PolynomialWords.ReducedProduct

/-! Read the reduced basis products back from the packed tensor. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWordMultiplication

open_ipra exports
open HeckeColengthMonicTensor (monicPowerWord monicProductWord monic_product_table_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

set_option autoImplicit false
set_option maxHeartbeats 460000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Each literal tensor entry is the corresponding coefficient of
the shared-width reduced word product on its two basis powers. -/
theorem monic_tensor_reduced_word_at (P N F i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P)))
    (hN : Γ ⊢[PRAAx] le (width P + width P) N)
    (hi : Γ ⊢[PRAAx] lt i (width P)) (hj : Γ ⊢[PRAAx] lt j (width P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let q := modulus P
    let D := width P
    let T := productTable P (monicProductWord q D F)
    Γ ⊢[PRAAx] basisProductEntry T i j l ≐
      digit q (reducedWordProduct q N D F (pw q i) (pw q j)) l :=
  (monic_product_table_at P F i j l (le_trans le_one_two hq) hD hi hj hl).eqTrans
    (digit_congr (.eqRefl (modulus P))
      (reduced_word_product_basis (modulus P) N (width P) F i j hq hF hN hi hj).eqSymm
      (.eqRefl l))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWordMultiplication
