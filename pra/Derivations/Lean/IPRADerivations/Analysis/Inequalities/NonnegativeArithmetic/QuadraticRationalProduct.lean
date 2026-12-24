import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.QuadraticMultiplicity
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalFractionProduct

/-! # Rational products of quadratic factors with repetitions

Store q ≥ 2 as g = q−2. A multiplicity bound d on the labels
bounds the rational product of (1+1/q²)^r by 2^(dr). -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.QuadraticProduct

open_ipra
open LeanProofs.IPRA.Foundations.FamilyComposition (mapFamily map_family_at)
open LeanProofs.IPRA.Foundations.NaturalHistogram (count)
open GaussianEuclideanDistanceName (fraction fraction_order subst_fraction)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteProduct (product product_fraction_code)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : PTm 2) (r : PTm 1)

def amplifier : PTm 2 :=
  let q := succ (succ g)
  let k := inst1 r (var 1)
  fraction (pw (succ (q*q)) k) (pw (q*q) k)

theorem amplifier_at (i y : PTm n) :
    let q := succ (succ (inst2 g i y))
    inst2 (amplifier g r) i y =
      fraction (pw (succ (q*q)) (inst1 r y)) (pw (q*q) (inst1 r y)) := by
  simp only [amplifier,inst2,subst_fraction,pw,subst_ap2,PTm.subst_succ,PTm.subst_mul,
    subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem amplifier_bound (N J y d : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N)))
    (cap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (count g (Syn.shift J) (Syn.shift y) (var 0)) (Syn.shift d))) :
    let a := product (amplifier g r) J y
    Γ ⊢[PRAAx] rationalLE scalarZero a ⋏ rationalLE a (fraction (pw two (d * inst1 r y)) one) := by
  let T := mapFamily denominator g
  let R := mapFamily numerator g
  let z := pairT zero y
  have pos : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶ le one (inst2 T (var 0) (Syn.shift z))) := by
    unfold T z
    ipra_enter [_hi] using [subst_pairT,PTm.subst_zero]
    ipra_rw [map_family_at,denominator_at]
    exact Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _)
  have eq := product_fraction_code (Γ := Γ) (amplifier g r) R T J y z (inst1 r y) pos (by
    unfold R T z
    ipra_enter [_hi] using [subst_pairT,PTm.subst_zero,subst_inst1]
    apply rationalEq_of_eq
    rw [amplifier_at]
    ipra_rw [map_family_at numerator,map_family_at denominator,numerator_at,denominator_at]
      using [subst_fraction,pw])
  have hd := pw_one_le (prod_one_le_bounded T z J pos) (inst1 r y)
  refine .andI (rationalLE_congr (.eqRefl _) eq.eqSymm ?_)
    (rationalLE_congr eq.eqSymm (.eqRefl _) ?_)
  · exact fraction_order zero one _ _ (le_refl _) hd (by ipra_le!)
  · apply fraction_order _ _ _ one hd (le_refl _)
    exact le_congr (one_mul _).eqSymm (.eqRefl _) (repeated g N J zero y d (inst1 r y) fit cap)

#print axioms amplifier_bound

end LeanProofs.IPRA.Analysis.QuadraticProduct
