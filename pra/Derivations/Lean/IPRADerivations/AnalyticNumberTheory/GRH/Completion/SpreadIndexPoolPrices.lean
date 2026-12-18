import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUniformReader
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexNumericRatios

/-! # Four comparisons using the prices of the reader and the input pool

Charge the reader on both sides and the nonnegative pool expense on
the right. The right bound then covers both the projected columns and
the first column before the basis change. The unused part of this
same bound goes to the volume multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open RationalLocalClearing (Readout)
open RationalPrimeValuation (value)
open RationalPrimeValuationOrder (zle_trans zle_add zle_refl)
open RationalWeightedLocal (fits fits_mono)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalTraceGram (Data)
open ThetaCosts (factor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p x d : PTm n} {z j b w : ZT n}

theorem PacketExponents.projected_mono (v : PacketExponents n) (f : ZT n)
    (h : Γ ⊢[PRAAx] zle b w) : Γ ⊢[PRAAx] zle (v.projected f b) (v.projected f w) :=
  zle_add (zle_refl _) (zle_add (zle_refl _) (zle_add (zle_refl _) h))

theorem PacketExponents.initial_le (v : PacketExponents n) (f : ZT n)
    (h : Γ ⊢[PRAAx] zle b w) : Γ ⊢[PRAAx] zle (v.initial f b) (v.projected f w) := by
  unfold initial projected
  ipra_zle zsl h

namespace BasisExponents

variable (a : Data 1) (L A B X Y r C : PTm 1)

def poolTests (p x : PTm n) (z j : ZT n) (d : PTm n) :=
  let u := computed a L A B X Y r C p x
  let f := value p (filling a p x)
  let right := u.right.projected f (j + ZT.ofNat d)
  let m := scalarAt a.degree x
  zle (u.left.projected f j) z ⋏ zle right z ⋏
    fits p (factor a A B x) m (u.gammaExponent a p x) ⋏
    fits p (factor a X Y x) m (z - right)

theorem numeric_of_pool (t : Readout n)
    (price : Γ ⊢[PRAAx] zle (value p (inverse a t p x)) j ⋏
      zle (value p (first a p x (scalarAt C x))) (j + ZT.ofNat d))
    (h : Γ ⊢[PRAAx] poolTests a L A B X Y r C p x z j d) :
    Γ ⊢[PRAAx] numericTests a L A B X Y r C t p x z := by
  let u := computed a L A B X Y r C p x
  let f := value p (filling a p x)
  have bound : Γ ⊢[PRAAx] zle (value p (inverse a t p x)) (j + ZT.ofNat d) := by
    ipra_zle zsl price.andE₁ + sl (zero_le d)
  have initial := u.right.initial_le f price.andE₂
  have left := zle_trans (u.left.projected_mono f price.andE₁) h.andE₁
  have right := zle_trans (u.right.projected_mono f bound) h.andE₂.andE₁
  refine .andI (.andI (zle_trans initial h.andE₂.andE₁) (.andI left right))
    (.andI h.andE₂.andE₂.andE₁ (fits_mono ?_ h.andE₂.andE₂.andE₂))
  exact zle_add (zle_refl z) (RationalPrimeValuationOrder.zle_neg initial)

#print axioms numeric_of_pool

end BasisExponents

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
