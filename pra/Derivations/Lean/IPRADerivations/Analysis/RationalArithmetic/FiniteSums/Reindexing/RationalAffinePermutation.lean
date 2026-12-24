import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalUnitPermutation

/-! # Affine permutations of rational sums

Translation by the residue of c followed by reindexing by the unit v
yields the index (c + vj) mod N. The offset c is unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalAffinePermutation

open_ipra
open GaussianRationalCyclicShift (shiftedBody shifted_at data subst_data)
open RationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_eq_of_affine (f g : PTm 2) (N c v x y : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (hv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (rem (Syn.shift c + Syn.shift v * var 0) (Syn.shift N)) (Syn.shift x) ≐
        inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] sum f N x ≐ sum g N y := by
  have pos := le_trans Common.one_le_two hN
  have small := (div_mod_at (x := c) (Common.pos_of_one_le pos)).andE₂
  refine (RationalCyclicShift.sum_eq_of_shift f (shiftedBody f) N (rem c N) x
    (data N (rem c N) x) pos (le_of_lt small) ?_).eqTrans
    (RationalUnitPermutation.sum_eq_of_unit _ g N v _ y hN hv ?_)
  · ipra_enter [_hi] using [subst_data,rem]
    ipra_scope i sh Δ
    exact (shifted_at f (sh N) (rem (sh c) (sh N)) (sh x) i).eqSymm
  · ipra_enter [hi] using [subst_data,rem]
    ipra_scope i sh Δ
    have hn := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
    have e := Division.rem_add_congr_all (Division.rem_idempotent (x := sh c) hn)
      (Division.rem_idempotent (x := sh v * i) hn)
    exact (shifted_at f (sh N) (rem (sh c) (sh N)) (sh x) (rem (sh v * i) (sh N))).eqTrans
      ((congrInst2 f e (.eqRefl _)).eqTrans (h.allOpen.wk.impE hi))

#print axioms sum_eq_of_affine

end LeanProofs.IPRA.Analysis.RationalAffinePermutation
