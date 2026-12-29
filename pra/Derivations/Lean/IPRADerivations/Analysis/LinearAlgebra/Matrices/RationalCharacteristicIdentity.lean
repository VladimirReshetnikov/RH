import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicHorner
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicAction

/-! # The characteristic identity in the trace pairing

The induction runs along a diagonal. After i coefficients the test
matrix is A^(m−i+1) W. Increasing i removes one power from the test
and the coefficient recurrence restores it. Thus W stays fixed and
the induction formula has no quantifier over test matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra

open RationalAlgebra (add_congr)
open RationalCyclicAction (power power_succ power_zero subst_power)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k : PTm n}

private theorem next_test (A W : PTm n) (h : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] matMul (power A m (succ (monus m k))) W m m m ≐
      matMul A (matMul (power A m (succ (monus m (succ k)))) W m m m) m m m := by
  ipra_rw [Common.monus_succ_of_lt h,power_succ A m (succ (monus m (succ k)))]
    using [subst_matMul,subst_power]
  exact matMul_assoc_code _ _ _ _ _ _ _

private theorem diagonal_step (A W : PTm n) (h : Γ ⊢[PRAAx] lt k m)
    (ih : let B := matMul (power A m (succ (monus m k))) W m m m
      Γ ⊢[PRAAx] matTrace (matMul (partialValue A m k) B m m m) m ≐ value A B m k) :
    let B := matMul (power A m (succ (monus m (succ k)))) W m m m
    Γ ⊢[PRAAx] matTrace (matMul (partialValue A m (succ k)) B m m m) m ≐ value A B m (succ k) := by
  intro B
  dsimp only at ih
  ipra_rw [next_test A W h] at ih using [subst_matTrace,subst_matMul,subst_value]
  exact ipra_chain [partial_succ A B (le_of_lt h),add_congr ih (.eqRefl _),← value_succ A B h]

private theorem diagonal (A W : PTm n) (hk : Γ ⊢[PRAAx] le k m) :
    let B := matMul (power A m (succ (monus m k))) W m m m
    Γ ⊢[PRAAx] matTrace (matMul (partialValue A m k) B m m m) m ≐ value A B m k := by
  dsimp only
  ipra_induct_upto k (trivial) using [subst_matTrace,subst_matMul,subst_partialValue,subst_power,subst_value]
  · exact (partial_zero _ _ _).eqTrans (value_zero _ _ _).eqSymm
  ipra_step [ih,ht] with [hk] using [subst_matTrace,subst_matMul,subst_partialValue,subst_power,subst_value]
  ipra_scope i sh Δ
  exact diagonal_step (sh A) (sh W) (le_trans ht hk) ih

theorem trace_prefix (A W m : PTm n) :
    let B := matMul A W m m m
    Γ ⊢[PRAAx] matTrace (matMul (partialValue A m m) B m m m) m ≐ value A B m m := by
  have e := diagonal A W (le_refl (Γ := Γ) m)
  have first := product_code (matMul_congr_left W m m m (matMul_id_right (Γ := Γ) A m m))
  dsimp only at e
  ipra_rw [monus_self m,power_succ A m zero,power_zero A m,first] at e using
    [subst_matTrace,subst_matMul,subst_power,subst_value]
  exact e

theorem trace_characteristic (A W m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul (partialValue A m (succ m)) W m m m) m ≐ scalarZero :=
  ipra_chain [partial_succ A W (le_refl m),add_congr (trace_prefix A W m) (.eqRefl _),← value_end A W m]

#print axioms trace_prefix
#print axioms trace_characteristic

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
