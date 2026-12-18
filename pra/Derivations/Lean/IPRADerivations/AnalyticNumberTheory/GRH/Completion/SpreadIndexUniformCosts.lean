import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformPrices

/-! # Paying both projected blocks from the reader alone

The primary packet addresses lie in the initial list. Thus the prices
computed on that list work unchanged after appending the gamma and
volume ratios and the selected basis. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 12800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDivision (divide reciprocal)
open RationalLocalClearing (Readout)
open RationalMatrixValuation (optimalScale_value)
open RationalPrimeValuation (nonzero value value_ratio)
open RationalWeightedLocal (weightLe after_scaling)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexSplit (scalar)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p x M : PTm n} {j z : ZT n}
variable (a : Data 1) (L A B X Y r C : PTm 1) (t : Readout n)

theorem projected_after (v : PacketExponents n) (c : PTm n) {s k : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] nonzero M ⋏ zle (s-z) (value p M))
    (price : Γ ⊢[PRAAx] zle (value p (inverse a t p x)) k)
    (id : Γ ⊢[PRAAx] ZT.eq (v.projected (value p (filling a p x)) k) s) :
    let f := filling a p x
    let b := inverse a t p x
    Γ ⊢[PRAAx] weightLe p (multiply f ((v.weights p f c).projectedWeight b))
      (divide (scalar p z) (reciprocal M)) := by
  intro f b
  have hf : Γ ⊢[PRAAx] nonzero f := (optimalScale_value _ _ _ hp).andE₁
  have hb : Γ ⊢[PRAAx] nonzero b := (optimalScale_value _ _ _ hp).andE₁
  have q : Γ ⊢[PRAAx] nonzero (scalar p z) ⋏ ZT.eq (value p (scalar p z)) z :=
    value_ratio _ _ _ hp
  refine after_scaling hp hm.andE₁
    (v.projected_value c hp (.andI hf (ZT.derive rfl)) (.andI hb (ZT.derive rfl))) q ?_
  have h := v.projected_mono (value p f) price
  ipra_zle zsl h + zsl hm.andE₂ with -ZT.toZ_eq id

theorem uniform_costs {α β : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ranges : Γ ⊢[PRAAx] (primaryRanges a L).subst (fun _ => x))
    (price : Γ ⊢[PRAAx] zle (value p (inverse a t p x)) j)
    (left : Γ ⊢[PRAAx] nonzero α ⋏ zle (leftCost a L r p x j - z) (value p α))
    (right : Γ ⊢[PRAAx] nonzero β ⋏ zle (rightCost a L r p x j zero - z) (value p β)) :
    let u := (computed a L A B X Y r C p x).costs a p x (scalarAt C x) z
    let b := inverse a t p x
    let paid := fun (v : ThetaWeights n) m =>
      weightLe p (multiply v.filling (v.projectedWeight b)) (divide (scalar p z) (reciprocal m))
    Γ ⊢[PRAAx] paid u.left α ⋏ paid u.right β := by
  have h := computed_costs a L r A B X Y C p x j zero ranges
  have h' : Γ ⊢[PRAAx] zle (value p (inverse a t p x)) (j + ZT.ofNat zero) := by
    ipra_zle zsl price
  let c := first a p x (scalarAt C x)
  exact .andI (projected_after a t _ c hp left price h.andE₁)
    (projected_after a t _ c hp right h' h.andE₂)

#print axioms projected_after
#print axioms uniform_costs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents
