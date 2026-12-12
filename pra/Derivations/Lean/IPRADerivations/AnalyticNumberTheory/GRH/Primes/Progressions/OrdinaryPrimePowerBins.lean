import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimeBands
import IPRADerivations.Core.Division

/-! Relative separation inside an integer bin. The ratios x/u
and y/v are at least one. If multiplication by H puts them in
the same unit bin, then H times either ratio is strictly less
than H+1 times the other. All comparisons use cross products. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem bin_upper (H x y u v : PTm n)
    (hy : Γ ⊢[PRAAx] le v y) (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (he : Γ ⊢[PRAAx] quo (H*x) u ≐ quo (H*y) v) :
    Γ ⊢[PRAAx] lt (H*(x*v)) (succ H*(y*u)) := by
  have upper := Division.lt_mul_succ_quo (x := H*x) (Common.pos_of_one_le hu)
  have lower := Division.mul_quo_le (x := H*y) (Common.pos_of_one_le hv)
  ipra_rw [he] at upper
  ipra_le 𝔞 v*sl upper + 𝔞 u*sl lower + 𝔞 u*sl hy + sl hv

theorem bins_both (H x y u v : PTm n)
    (hx : Γ ⊢[PRAAx] le u x) (hy : Γ ⊢[PRAAx] le v y)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (he : Γ ⊢[PRAAx] quo (H*x) u ≐ quo (H*y) v) :
    Γ ⊢[PRAAx] lt (H*(x*v)) (succ H*(y*u)) ⋏ lt (H*(y*u)) (succ H*(x*v)) :=
  .andI (bin_upper H x y u v hy hu hv he) (bin_upper H y x v u hx hv hu he.eqSymm)

theorem bins (H x y u v : PTm n)
    (hx : Γ ⊢[PRAAx] le u x) (hy : Γ ⊢[PRAAx] le v y)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (he : Γ ⊢[PRAAx] quo (H*x) u ≐ quo (H*y) v) :
    Γ ⊢[PRAAx] lt (H*(x*v)) (succ H*(y*u)) :=
  (bins_both H x y u v hx hy hu hv he).andE₁

#print axioms bins
#print axioms bins_both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
