import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-! # Reordering rational factors and splitting natural multipliers -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalNaturalProducts

open_ipra
open RationalArithmetic (add multiply)
open RationalAlgebra (multiply_associative multiply_congr multiply_commutative add_congr)
open GaussianRationalSyntheticBounds (natCode natCode_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem multiply_interchange (x y z : PTm n) :
    Γ ⊢[PRAAx] multiply x (multiply y z) ≐ multiply y (multiply x z) :=
  (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))

theorem multiply_split_nat (x i j : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode (i+j)) x ≐ add (multiply (natCode i) x) (multiply (natCode j) x) :=
  (multiply_commutative _ _).eqTrans ((multiply_congr (.eqRefl _) (natCode_add i j).eqSymm).eqTrans
    ((RationalAlgebra.multiply_add _ _ _).eqTrans (add_congr (multiply_commutative _ _) (multiply_commutative _ _))))

theorem multiply_shuffle (a b c d : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply a b) (multiply c d) ≐ multiply (multiply a c) (multiply b d) :=
  (multiply_associative _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) (multiply_interchange _ _ _)).eqTrans (multiply_associative _ _ _).eqSymm)

#print axioms multiply_interchange
#print axioms multiply_split_nat
#print axioms multiply_shuffle

end LeanProofs.IPRA.Analysis.RationalNaturalProducts
