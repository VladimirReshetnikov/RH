import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalStrictFractions
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCommonScale

/-! # Strict comparison of a scaled product and a single fraction -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCommonScale

open_ipra
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply represents)
open RationalRepresentations (scalar_add_same scalar_congr)
open RationalSignedInteger (natCode natCode_represents)
open RationalValueBounds (strict_of_representations)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y a b D N E : PTm n}

theorem sum_represents (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] represents X (ZT.ofNat a) D)
    (hy : Γ ⊢[PRAAx] represents Y (ZT.ofNat b) D) :
    Γ ⊢[PRAAx] represents (add X Y) (ZT.ofNat (a+b)) D := by
  refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) (scalar_add_same _ _ _ _ _ hD hx hy)
  ipra_lc

theorem scaled_represents (k : PTm n) (hx : Γ ⊢[PRAAx] represents X (ZT.ofNat a) D) :
    Γ ⊢[PRAAx] represents (multiply (natCode k) X) (ZT.ofNat (k*a)) D :=
  scalar_congr (.eqRefl _) (ZT.eq_refl _) (one_mul D)
    (product_represents (natCode_represents k) hx)

/-- At scale D = N E, the comparison N (a/D²) < b/D reduces to a < E b. -/
theorem scaled_gap (hN : Γ ⊢[PRAAx] le one N) (hE : Γ ⊢[PRAAx] le one E)
    (hx : Γ ⊢[PRAAx] represents X (ZT.ofNat a) ((N*E)*(N*E)))
    (hy : Γ ⊢[PRAAx] represents Y (ZT.ofNat b) (N*E))
    (h : Γ ⊢[PRAAx] lt a (E*b)) :
    Γ ⊢[PRAAx] neg (rationalLE Y (multiply (natCode N) X)) := by
  have hD := Common.one_le_mul N E hN hE
  have cross : Γ ⊢[PRAAx] lt (N*a*(N*E)) (b*((N*E)*(N*E))) := by
    refine lt_congr ?_ ?_ (Order.mul_lt_mul_right (Common.one_le_mul _ _ hN hD) h) <;> ipra_ring
  have strict := strict_of_representations (scaled_represents N hx) hy cross
  exact .impI (le_lt_absurd _ .hyp0 strict.wk)

#print axioms sum_represents
#print axioms scaled_represents
#print axioms scaled_gap

end LeanProofs.IPRA.Analysis.RationalCommonScale
