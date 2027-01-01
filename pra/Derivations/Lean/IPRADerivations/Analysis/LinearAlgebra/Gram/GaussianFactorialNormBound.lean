import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianFactorialNorm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerRowMass
import IPRADerivations.Core.ScaledSumOrder

/-! # A factorial norm bound independent of the buffer width

For each summand, charge one copy of its coefficient magnitude to
the row sum. The remaining factor costs at most t! times the row sum.
In particular a common bound on the factorial and row sum suffices
for a cubic estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.GaussianFactorialNorm

open_ipra
open LeanProofs.IPRA.Combinatorics.Multinomial (fockWeight fock_le)
open GaussianIntegerCell (mag)
open GaussianIntegerCells (rowMassBody rowMassBody_at rowMass subst_rowMass)
open GaussianPolynomialDeterminantTerms (cell)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T N t B j m e L : PTm n}

theorem mag_le_rowMass (B j : PTm n) (he : Γ ⊢[PRAAx] lt e m) :
    Γ ⊢[PRAAx] le (mag (cell B j e)) (rowMass B j m) :=
  le_congr (rowMassBody_at B j e) (.eqRefl _) (sum_term_le rowMassBody he)

theorem term_bound (T N t B j : PTm n) (he : Γ ⊢[PRAAx] lt e m) :
    Γ ⊢[PRAAx] le (inst2 body e (data T N t B j))
      (fact t * rowMass B j m * inst2 rowMassBody e (pairT B j)) := by
  have h := Common.mul_le_mul (fock_le (Γ := Γ) T N e t)
    (Common.mul_le_mul (mag_le_rowMass B j he) (le_refl (mag (cell B j e))))
  refine le_congr (body_at T N t B j e).eqSymm ?_ h
  exact (mul_assoc _ _ _).eqSymm.eqTrans (congrMul (.eqRefl _) (rowMassBody_at _ _ _).eqSymm)

theorem norm_bound (T N t B j m : PTm n) :
    Γ ⊢[PRAAx] le (norm T N t B j m) (fact t * rowMass B j m * rowMass B j m) := by
  refine sum_le_scaled_sum body rowMassBody _ _ _ _ ?_
  ipra_enter [he] using [subst_data,subst_rowMass,subst_pairT,fact]
  exact term_bound _ _ _ _ _ he

theorem norm_cube (T N : PTm n) (hf : Γ ⊢[PRAAx] le (fact t) L)
    (hb : Γ ⊢[PRAAx] le (rowMass B j m) L) :
    Γ ⊢[PRAAx] le (norm T N t B j m) (pw L (num 3)) := by
  refine le_trans (norm_bound _ _ _ _ _ _) (le_congr (.eqRefl _) ?_
    (Common.mul_le_mul (Common.mul_le_mul hf hb) hb))
  exact ((pw_succ L two).eqTrans (congrMul (Common.pw_two L) (.eqRefl L))).eqSymm

#print axioms mag_le_rowMass
#print axioms term_bound
#print axioms norm_bound
#print axioms norm_cube

end LeanProofs.IPRA.Analysis.GaussianFactorialNorm
