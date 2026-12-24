import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeMembership
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNorm

/-! # Relative size of a principal sublattice

When multiplication by X factors integrally through A, its
determinant divided by the index of A is an exact integer.
The relative cutoff is therefore precisely a scaled norm cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (weight_factor)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerBasis integerRect integer_regular)
open RationalMatrixAlgebra (matEq matMul)
open RationalStarAlgebraTraceForm (regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d X R A v : PTm n}

def relativeSize (E A d X : PTm n) := quo (norm E d X) (weight A d)

ipra_subst relativeSize [quo,subst_ap2,subst_norm,subst_weight]

theorem relative_size (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (nz : Γ ⊢[PRAAx] le one (weight A d))
    (ix : Γ ⊢[PRAAx] integerRect X d one) (ir : Γ ⊢[PRAAx] integerRect R d d)
    (factor : Γ ⊢[PRAAx] matEq (matMul A R d d d) (regRep E d X) d d) :
    Γ ⊢[PRAAx] relativeSize E A d X ≐ weight R d :=
  Division.quo_eq_mul (Common.pos_of_one_le nz)
    (weight_factor ia ir (integer_regular base ix) factor).eqSymm

theorem relative_exact (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (nz : Γ ⊢[PRAAx] le one (weight A d))
    (ix : Γ ⊢[PRAAx] integerRect X d one) (ir : Γ ⊢[PRAAx] integerRect R d d)
    (factor : Γ ⊢[PRAAx] matEq (matMul A R d d d) (regRep E d X) d d) :
    Γ ⊢[PRAAx] weight A d * relativeSize E A d X ≐ norm E d X :=
  (congrMul (.eqRefl _) (relative_size base ia nz ix ir factor)).eqTrans
    (weight_factor ia ir (integer_regular base ix) factor)

theorem relative_positive (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (nz : Γ ⊢[PRAAx] le one (weight A d))
    (ix : Γ ⊢[PRAAx] integerRect X d one) (ir : Γ ⊢[PRAAx] integerRect R d d)
    (factor : Γ ⊢[PRAAx] matEq (matMul A R d d d) (regRep E d X) d d)
    (pos : Γ ⊢[PRAAx] le one (norm E d X)) :
    Γ ⊢[PRAAx] le one (relativeSize E A d X) :=
  OrderTactics.one_le_of_mul_right
    (le_congr (.eqRefl _) (relative_exact base ia nz ix ir factor).eqSymm pos)

theorem relative_cutoff (v : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (nz : Γ ⊢[PRAAx] le one (weight A d))
    (ix : Γ ⊢[PRAAx] integerRect X d one) (ir : Γ ⊢[PRAAx] integerRect R d d)
    (factor : Γ ⊢[PRAAx] matEq (matMul A R d d d) (regRep E d X) d d) :
    Γ ⊢[PRAAx] Fm.iff (le (relativeSize E A d X) v) (le (norm E d X) (weight A d * v)) := by
  have eq := relative_exact base ia nz ix ir factor
  exact .andI (.impI (le_congr eq.wk (.eqRefl _) (mul_le_mul_left _ Prf.hyp0)))
    (.impI (Common.mul_cancel_le nz.wk (le_congr eq.eqSymm.wk (.eqRefl _) Prf.hyp0)))

#print axioms subst_relativeSize
#print axioms relative_size
#print axioms relative_exact
#print axioms relative_positive
#print axioms relative_cutoff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
