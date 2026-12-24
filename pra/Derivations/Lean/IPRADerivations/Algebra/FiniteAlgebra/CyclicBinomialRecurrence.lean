import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialAdjacent
import IPRADerivations.Analysis.RationalArithmetic.RationalAddCancellation

/-! # The quadratic recurrence from a finite shift law

Suppose that F is a rotated binomial transform of itself except
for a contribution E at degree zero. For Yᵢ = Fᵢ₊₁ + Fᵢ, expand
F·Y and Y·F using their second factors. Both expansions contain
the same rotated term by the exchange identity. Cancelling it
gives F·F = Y at every coordinate fixed by E in the two degrees
in question. Only the terms through degree m+1 are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicBinomial

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (add_congr)
open RationalArithmetic (add add_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d k m x c E : PTm n} {f : PTm 2}

theorem forward_down (h : Γ ⊢[PRAAx] forward f d k (succ m) x) :
    Γ ⊢[PRAAx] forward f d k m x := by
  unfold forward
  ipra_enter [hi,hb] with [h] using [subst_forward]
  exact forward_at h hi (le_trans hb (le_of_lt (le_refl (succ _))))

theorem adjacent_fixed (hc : Γ ⊢[PRAAx] lt c d)
    (h₀ : Γ ⊢[PRAAx] coord d E (inst2 f m x) c ≐ entry (inst2 f m x) c)
    (h₁ : Γ ⊢[PRAAx] coord d E (inst2 f (succ m) x) c ≐ entry (inst2 f (succ m) x) c) :
    Γ ⊢[PRAAx] coord d (inst2 (adjacent f) m (pairT d x)) E c ≐
      add (entry (inst2 f (succ m) x) c) (entry (inst2 f m x) c) :=
  ipra_chain [coord_comm _ E hc, coord_congr (.eqRefl E) (adjacent_at f d m x),
    rational_coordinate_add_right _ _ _ _ _ _, add_congr h₁ h₀]

theorem quadratic (hk : Γ ⊢[PRAAx] lt k d) (hc : Γ ⊢[PRAAx] lt c d)
    (h : Γ ⊢[PRAAx] forward f d k (succ m) x)
    (seed : Γ ⊢[PRAAx] inst2 f zero x ≐ rationalAdd d E (phaseVector d k (binomialVector f d zero x)))
    (h₀ : Γ ⊢[PRAAx] coord d E (inst2 f m x) c ≐ entry (inst2 f m x) c)
    (h₁ : Γ ⊢[PRAAx] coord d E (inst2 f (succ m) x) c ≐ entry (inst2 f (succ m) x) c) :
    Γ ⊢[PRAAx] product f f d c m x x ≐
      add (entry (inst2 f (succ m) x) c) (entry (inst2 f m x) c) := by
  have swap := product_translate f (adjacent f) m x (pairT d x) (back_lt k hc)
  refine RationalDivision.cancel_add_right
    (c := product f (translate (adjacent f)) d (back d k c) m x (pairT d (pairT d x)))
    ?_ (RationalBinomial.transform_guard _ _ _) (add_guard _ _)
  exact ipra_chain [
    ← product_adjacent f x hk hc h,
    product_comm f (adjacent f) m x (pairT d x) hc,
    product_seed f (adjacent f) m x (pairT d x) E hk hc (forward_down h) seed,
    add_congr (adjacent_fixed hc h₀ h₁) swap.eqSymm]

#print axioms forward_down
#print axioms adjacent_fixed
#print axioms quadratic

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicBinomial
