import IPRADerivations.Algebra.DividedPowers.MarkedIdentity
import IPRADerivations.Algebra.DividedPowers.TableHalving
import IPRADerivations.Algebra.DividedPowers.TableRestriction

/-! # Reading the balance of the two quadratic corrections

The relative speed need not be invertible. An odd modulus suffices
to recover the new correction parameter from twice its value. All
equalities in the table ring allow unreduced coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit twice_half_mod)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem restrict_constant (d : PTm n) (hd : Γ ⊢[PRAAx] le d c.N) (a : PTm n) :
    restrict c d hd (constantTable c a) = constantTable (atLength c d) a :=
  of_table_const_long (atLength c d) _ _ hd

theorem restrict_marked_change (d : PTm n) (hd : Γ ⊢[PRAAx] le d c.N) {a A t r : PTm n}
    (h : Marked.Change (constantTable c a) (constantTable c A)
      (constantTable c t) (constantTable c r)) :
    let b := atLength c d
    Marked.Change (constantTable b a) (constantTable b A) (constantTable b t) (constantTable b r) := by
  have ht := congrArg (restrict c d hd) h.tangent
  have hs := congrArg (restrict c d hd) h.speed
  have hq := congrArg (restrict c d hd) h.quadratic
  simp only [map_mul,map_pow,map_add,map_sub,map_one,map_ofNat,restrict_constant] at ht hs hq
  exact ⟨ht,hs,hq⟩

theorem unit_mul_of_constant_eq (hn : Γ ⊢[PRAAx] le one c.N) {a b : PTm n}
    (eq : constantTable c a = constantTable c b) :
    let U := coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S)
    Γ ⊢[PRAAx] U a ≐ U b := by
  intro U
  have fixed (z : PTm n) : Γ ⊢[PRAAx] U (U z) ≐ U z :=
    (coeff_mul_assoc _ _ _ _ _ _ _ c.hq c.hF c.hR).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (unit_square _ _ _ _ c.hq c.hF c.hR) (.eqRefl _))
  exact of_table_const_exact c hn (fixed a) (fixed b)
    ((constant_table_mul c _ _).trans ((congrArg (_ * ·) eq).trans (constant_table_mul c _ _).symm))

theorem marked_correction (p t r h H : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (balance : 2 * (constantTable c h - constantTable c r^2 * constantTable c H) =
      -(tableScalar c p * constantTable c t)) :
    let scale := coeffScale c.q c.F
    let mul := coeffMul c.q c.F c.R c.S
    ∃ u, (Γ ⊢[PRAAx] scale (pred c.q) t ≐ scale two u) ∧
      constantTable c h = constantTable c (coeffAdd c.q c.F (scale p u)
        (mul (coeffPower c.q c.F c.R c.S r two) H)) := by
  intro scale mul
  let a := scale (pred c.q) t
  let u := scale (halfUnit c.q) a
  have pos := table_modulus_pos c
  have half : Γ ⊢[PRAAx] a ≐ scale two u := by
    unfold u a scale
    apply Prf.eqSymm
    refine (scale_mul _ _ _ _ _ pos).eqTrans ((coeff_scale_rem _ _ _ _ pos).eqTrans ?_)
    refine Prf.eqTrans ?_ (Prf.eqTrans (coeff_scale_rem c.q c.F one (coeffScale c.q c.F (pred c.q) t) pos).eqSymm ?_)
    ipra_rw [twice_half_mod _ pos odd] using [subst_coeffScale]
    refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
    ipra_rw [one_mul] using [subst_coeffScale]
  refine ⟨u,half,?_⟩
  have hu : 2 * constantTable c u = -constantTable c t :=
    (table_double_half c odd a).trans (of_table_const_neg c t)
  have sq : constantTable c (coeffPower c.q c.F c.R c.S r two) = constantTable c r ^ 2 :=
    of_table_const_square c r
  apply table_two_cancel c odd
  unfold scale mul
  rw [constant_table_add,constant_table_scale,constant_table_mul,sq]
  linear_combination balance - tableScalar c p * hu

#print axioms restrict_constant
#print axioms restrict_marked_change
#print axioms unit_mul_of_constant_eq
#print axioms marked_correction

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
