import IPRADerivations.Combinatorics.InjectionPreimage
import IPRADerivations.Combinatorics.NaturalReindex
import IPRADerivations.Core.BlockSum

/-! # Partition a sum by consecutive blocks of keys

The key assigns each input a distinct position in the same interval.
Reading the inputs in increasing key order preserves the sum. When the
interval has size c times h, this gives c blocks of h inputs each. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.FiniteRetraction

open_ipra
open LeanProofs.IPRA.Foundations.BoundedInverse

open LeanProofs.IPRA.BlockSum (block_sum blkB)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm 2} {N z : PTm n}

def ordered (F p : PTm 2) : PTm 2 :=
  inst2 F (boundedPreimage p (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) (sndT (var 1))

def params (N z y : PTm n) := pairT (pairT N z) y

theorem ordered_at (F p : PTm 2) (N z y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (ordered F p) i (params N z y) ≐ inst2 F (boundedPreimage p N z i) y := by
  unfold params
  ipra_eval! [ordered,subst_inst2,subst_boundedPreimage]

theorem ordered_sum (F : PTm 2) (y : PTm n)
    (range : Γ ⊢[PRAAx] boundedRange p N z) (inj : Γ ⊢[PRAAx] boundedInjective p N z) :
    Γ ⊢[PRAAx] ap2 (sumF (ordered F p)) N (params N z y) ≐ ap2 (sumF F) N y := by
  refine natural_sum _ _ _ _ (reverse_embeds range inj) (.allImpI ?_)
  simp only [params,Syn.shift,subst_pairT]
  exact (ordered_at _ _ _ _ _ _).eqTrans
    (congrInst2 _ (preimage_at _ _ _ _).eqSymm (.eqRefl _))

theorem block_sum_at (F : PTm 2) (y : PTm n) {c h : PTm n}
    (range : Γ ⊢[PRAAx] boundedRange p N z) (inj : Γ ⊢[PRAAx] boundedInjective p N z)
    (size : Γ ⊢[PRAAx] c*h ≐ N) :
    Γ ⊢[PRAAx] ap2 (sumF F) N y ≐ ap2 (sumF (blkB (ordered F p))) c (pairT h (params N z y)) :=
  (ordered_sum F y range inj).eqSymm.eqTrans
    ((congrAp2 _ size.eqSymm (.eqRefl _)).eqTrans (block_sum _ _ _ _))

#print axioms ordered_at
#print axioms ordered_sum
#print axioms block_sum_at

end LeanProofs.IPRA.Combinatorics.FiniteRetraction
