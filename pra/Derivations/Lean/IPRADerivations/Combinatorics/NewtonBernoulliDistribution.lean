import IPRADerivations.Combinatorics.NewtonBernoulliLifts

/-! # Distribution of the integer Newton coefficients

Compare the expansions of a progression of length hm and its h
residue classes, all at the same modulus hN. Their common factorial
is independent of the length. After cancelling h a single sufficiently
large choice of m identifies the coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Algebra.IntegerLinearTerm (expansion)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.IntOrder (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h : PTm n}

private theorem scaled (N k a m : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] ZT.eq
      (expansion m (beta (h*N) (succ k) (h*a))
        (ZT.ofNat h * remainder (h*N) (succ k) (h*a) (h*m)))
      (expansion m (ZT.ofNat (pw h k) * lifts (h*N) (succ k) a N h)
        (ZT.ofNat (pw h k) * tails (h*N) (succ k) a N m h)) := by
  have split := (powerSum_distribution (Γ := Γ) N (succ k) a h m).eqTrans
    (congrMul (pw_succ h k) (.eqRefl _))
  apply zt_mul_eq_cancel_nat_left hh
  ipra_lc [expansion]
    𝔞 (fact (succ (succ k))) * natEq split -
    ZT.toZ_eq (powerSum_expansion (Γ := Γ) (h*N) (succ k) (h*a) (h*m)) +
    𝔞 (pw h k * h) * ZT.toZ_eq (progression_expansion (Γ := Γ) N (succ k) a h m)

/-- No restriction on the starting value or on the step N is required. -/
theorem distribution (N k a : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] ZT.eq (beta (h*N) (succ k) (h*a))
      (ZT.ofNat (pw h k) * lifts (h*N) (succ k) a N h) := by
  let d := beta (h*N) (succ k) (h*a) - ZT.ofNat (pw h k) * lifts (h*N) (succ k) a N h
  exact Algebra.IntegerLinearTerm.unique (le_refl (succ (zabs d))) (scaled N k a (succ (zabs d)) hh)

#print axioms distribution

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
