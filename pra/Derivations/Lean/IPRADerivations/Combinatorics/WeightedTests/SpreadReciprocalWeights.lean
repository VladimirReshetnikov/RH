import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.SubstCommand

/-! # Reciprocal weights with a common denominator

The weight at i multiplies the prefix before i by the suffix after i.
Factoring the full product this way uses no division and remains valid
even if a divisor vanishes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm 2} {N i z : PTm n}

def denominator (d : PTm 2) (N z : PTm n) := ap2 (prodF d) N z

ipra_subst denominator

def reciprocal (d : PTm 2) : PTm 2 :=
  let i := var (n := 2) 0
  let N := fstT (var 1)
  let z := sndT (var 1)
  ap2 (prodF d) i z * ap2 (prodF (offB d)) (monus N (succ i)) (pairT (succ i) z)

theorem reciprocal_at (d : PTm 2) (i N z : PTm n) :
    Γ ⊢[PRAAx] inst2 (reciprocal d) i (pairT N z) ≐
      ap2 (prodF d) i z * ap2 (prodF (offB d)) (monus N (succ i)) (pairT (succ i) z) := by
  ipra_eval [reciprocal]

theorem reciprocal_mul (d : PTm 2) (z : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] denominator d N z ≐ inst2 d i z * inst2 (reciprocal d) i (pairT N z) := by
  refine (SumTactics.prod_split_of_le d (M := succ i) hi).eqTrans ?_
  ipra_rw [SumTactics.prod_succ',reciprocal_at]
  ipra_ring

theorem denominator_pos (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    le one (inst2 d (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] le one (denominator d N z) :=
  prod_one_le_bounded d z N h

#print axioms reciprocal_mul
#print axioms denominator_pos

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
