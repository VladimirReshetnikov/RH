import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Combinatorics.CatalanNarayana
import IPRADerivations.Combinatorics.GuardedBinomial

/-! # Guarded binomial coefficients as rational weights

The weights vanish beyond the end of a row. Two successive choices
of disjoint subsets give equal products throughout the enclosing
rectangle, including the indices outside the triangle. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalBinomial

open_ipra
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArithmetic (add multiply)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalSignedInteger (natCode subst_natCode natCode_congr natCode_add natCode_multiply)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.CatalanNarayana (gb_symm)
open LeanProofs.IPRA.Combinatorics.Stirling (gle)
open LeanProofs.IPRA.Combinatorics.Vandermonde
  (gb congrGb gb_zero gb_self gb_above gb_pascal gb_eq_binom gb_disjoint)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i : PTm n}

def coeff (m i : PTm n) := natCode (gb m i)
ipra_subst coeff [subst_natCode,gb,gle,binom,bden,fact]

def weights : PTm 2 := coeff (var 1) (var 0)

theorem weights_eval (m i : PTm n) : inst2 weights i m = coeff m i := by
  simp only [weights,inst2,subst_coeff,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem weights_at (m i : PTm n) : Γ ⊢[PRAAx] inst2 weights i m ≐ coeff m i := by
  rw [weights_eval]
  exact .eqRefl _

theorem coeff_congr {m' i' : PTm n} (hm : Γ ⊢[PRAAx] m ≐ m') (hi : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] coeff m i ≐ coeff m' i' :=
  natCode_congr (congrGb hm hi)

theorem coeff_binom (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] coeff m i ≐ natCode (binom m i) :=
  natCode_congr (gb_eq_binom hi)

theorem coeff_above (hi : Γ ⊢[PRAAx] lt m i) :
    Γ ⊢[PRAAx] coeff m i ≐ scalarZero :=
  natCode_congr (gb_above hi)

theorem coeff_zero (m : PTm n) : Γ ⊢[PRAAx] coeff m zero ≐ scalarOne :=
  natCode_congr (gb_zero m)

theorem coeff_self (m : PTm n) : Γ ⊢[PRAAx] coeff m m ≐ scalarOne :=
  natCode_congr (gb_self m)

theorem coeff_reflect (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] coeff m (monus m i) ≐ coeff m i :=
  natCode_congr (gb_symm hi)

theorem coeff_pascal (m i : PTm n) :
    Γ ⊢[PRAAx] coeff (succ m) (succ i) ≐ add (coeff m (succ i)) (coeff m i) :=
  (natCode_congr (gb_pascal m i)).eqTrans (natCode_add _ _).eqSymm

theorem coeff_disjoint (m i j : PTm n) :
    Γ ⊢[PRAAx] multiply (coeff m i) (coeff (monus m i) j) ≐
      multiply (coeff m j) (coeff (monus m j) i) :=
  (natCode_multiply _ _).eqTrans ((natCode_congr (gb_disjoint m i j)).eqTrans
    (natCode_multiply _ _).eqSymm)

theorem disjoint_scaled (m i j x y : PTm n) (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] multiply (coeff m i) (multiply (coeff (monus m i) j) x) ≐
      multiply (coeff m j) (multiply (coeff (monus m j) i) y) :=
  (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (coeff_disjoint m i j) h).eqTrans (multiply_associative _ _ _))

#print axioms subst_coeff
#print axioms weights_eval
#print axioms weights_at
#print axioms coeff_congr
#print axioms coeff_binom
#print axioms coeff_above
#print axioms coeff_zero
#print axioms coeff_self
#print axioms coeff_reflect
#print axioms coeff_pascal
#print axioms coeff_disjoint
#print axioms disjoint_scaled

end LeanProofs.IPRA.Analysis.RationalBinomial
