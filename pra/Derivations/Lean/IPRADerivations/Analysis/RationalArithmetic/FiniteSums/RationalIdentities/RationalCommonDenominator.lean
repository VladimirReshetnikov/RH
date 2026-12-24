import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Summing fractions over a common denominator

The entries and their numerators may use independent parameters.
All equalities below concern the output codes of the sum programs. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArithmetic (add multiply)
open RationalNonnegativePowers (nat_mul_fraction)
open RationalSumAdditivity (addedBody added_term sum_additive)
open RationalSumConstants (sum_nat_codes)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

variable {M : PRAModel} {x : M.V} {F G A : PTm 2} {k y z w d : PTm 1}

theorem sum_eq_on (rows : ∀ i, lt i k ∈ theory M x → (term F i y ≐ term G i z) ∈ theory M x) :
    (sum F k y ≐ sum G k z) ∈ theory M x := by
  have all := (bounded_iff M x (inst2 F (var 0) (Syn.shift y) ≐ inst2 G (var 0) (Syn.shift z))
    trivial k).mpr (by
      simpa only [term,Fm.subst_eq,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using rows)
  exact ipra_fact [all] => RationalKernel.sum_eq _ _ _ _ _ all

theorem sum_add_on (rows : ∀ i, lt i k ∈ theory M x →
    (term F i y ≐ add (term G i z) (term A i w)) ∈ theory M x) :
    (sum F k y ≐ add (sum G k z) (sum A k w)) ∈ theory M x := by
  have eq := sum_eq_on (M := M) (x := x) (k := k) (F := F) (y := y)
    (G := addedBody G A) (z := pairT z w) (by
      intro i hi
      ipra_derive [row := rows i hi]
      exact row.eqTrans (added_term G A i z w).eqSymm)
  exact ipra_fact [eq] => eq.eqTrans (sum_additive G A k z w)

private theorem scaled_fraction {n : ℕ} {Γ : List (Fm PTm n)} {D : PTm n}
    (a : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] multiply (fraction one D) (natCode a) ≐ fraction a D :=
  (multiply_commutative _ _).eqTrans (nat_mul_fraction hd (Common.mul_one_right _))

theorem sum_common (hd : le one d ∈ theory M x)
    (rows : ∀ i, lt i k ∈ theory M x → (term F i y ≐ fraction (inst2 A i z) d) ∈ theory M x) :
    (sum F k y ≐ fraction (ap2 (sumF A) k z) d) ∈ theory M x := by
  have eq := sum_eq_on (M := M) (x := x) (k := k) (F := F) (y := y)
    (G := scaledBody (natCode A)) (z := pairT (fraction one d) z) (by
      intro i hi
      ipra_derive [hd,row := rows i hi]
      refine row.eqTrans (.eqTrans ?_ (scaled_term (natCode A) i _ z).eqSymm)
      simp only [term,inst2,subst_natCode]
      exact (scaled_fraction _ hd).eqSymm)
  ipra_derive [eq,hd]
  exact eq.eqTrans ((sum_homogeneous (natCode A) k (fraction one d) z).eqTrans
    ((multiply_congr (.eqRefl _) (sum_nat_codes A k z)).eqTrans (scaled_fraction _ hd)))

#print axioms sum_eq_on
#print axioms sum_add_on
#print axioms sum_common

end LeanProofs.IPRA.Analysis.RationalFiniteSum
