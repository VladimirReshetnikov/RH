import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainFold

/-! The weighted local integer exponents give the signed gain
numerator used by the short-column comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainColumnBudget

open_ipra
open TerminalGainFold (net_gain_le roundedWeighted weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- With the actual allowed losses paid by `E` and the one-copy
logarithmic charge paid by `B`, the net gain is bounded by the
computed exponent fold. Its positive and negative parts can be read
unchanged in the long comparison. -/
theorem column_gain (g l d w : PTm 2) (N x E B : PTm n)
    (positive : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ le one (inst2 d (var 0) (Syn.shift x))))
    (loss : Γ ⊢[PRAAx] le (ap2 (sumF (l*w)) N x) E)
    (rounded : Γ ⊢[PRAAx] le (ap2 (sumF (d*w)) N x) B) :
    let gain := ap2 (sumF (g*w)) N x
    let total := (roundedWeighted ⟨g,l⟩ d w).sum N x
    Γ ⊢[PRAAx] zle (ZT.ofNat gain-ZT.ofNat E-ZT.ofNat B)
      (ZT.ofNat total.pos-ZT.ofNat total.neg) := by
  intro gain total
  have h := net_gain_le (⟨g,l⟩ : ZB) d w N x B positive rounded
  apply zle_of_comb (zsl h+sl loss) ?_ (nn_add (nn_zsl h) (nn_sl loss))
  simp only [zsl_def,sl_def,ZT.toZ_sub,ZT.toZ_ofNat,ZB.toZ_sum,weighted,gain]
  dsimp only [total,ZB.sum]
  ring

#print axioms column_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainColumnBudget
