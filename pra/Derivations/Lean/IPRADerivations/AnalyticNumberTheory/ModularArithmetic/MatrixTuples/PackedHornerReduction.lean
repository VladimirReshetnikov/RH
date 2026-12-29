import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorner
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPowerIntertwine
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReductionSum

/-! # Evaluation commutes with reduction of a packed matrix

The coefficient program is the same at both moduli. It can use any
natural representatives, as the scalar matrices already reduce them. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p Q : PTm n}

theorem changeBase_matrixPower (m A k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (h : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] changeBase Q p m m (matrixPower Q m A k) ≐
      matrixPower p m (changeBase Q p m m A) k := by
  ipra_induct k using [subst_changeBase,subst_matrixPower]
  · ipra_rw* [matrixPower_zero] using [subst_changeBase]
    exact changeBase_unit _ hp hQ
  ipra_step [ih] with [hp,hQ,h] using [subst_changeBase,subst_matrixPower,dvd]
  ipra_rw* [matrixPower_succ] using [subst_changeBase]
  exact (changeBase_mul _ _ _ _ _ (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hQ) h).eqTrans (mul_eq _ _ _ _ (.eqRefl _) ih)

theorem changeBase_hornerStep (m A R a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (h : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] changeBase Q p m m (hornerStep Q m A R a) ≐
      hornerStep p m (changeBase Q p m m A) (changeBase Q p m m R) a := by
  have u := le_trans Common.one_le_two hp
  have v := le_trans Common.one_le_two hQ
  exact (changeBase_add _ _ _ _ u v h).eqTrans
    (add_eq _ _ _ (changeBase_mul _ _ _ _ _ u v h) (changeBase_scalarMatrix _ _ hp hQ h))

theorem changeBase_horner (H : PTm 2) (m A z k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (h : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] changeBase Q p m m (horner H Q m A z k) ≐
      horner H p m (changeBase Q p m m A) z k := by
  ipra_induct k using [subst_changeBase,subst_horner]
  · ipra_rw* [horner_zero] using [subst_changeBase]
    exact changeBase_zero _ _ (le_trans Common.one_le_two hp) (le_trans Common.one_le_two hQ)
  ipra_step [ih] with [hp,hQ,h] using [subst_changeBase,subst_horner,dvd]
  ipra_rw* [horner_succ] using [subst_changeBase]
  exact (changeBase_hornerStep _ _ _ _ hp hQ h).eqTrans (by ipra_rw [ih] using [subst_hornerStep])

theorem reduce_power_annihilator {A m z d j C : PTm n} {H : PTm 2}
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (h : Γ ⊢[PRAAx] dvd p Q)
    (red : Γ ⊢[PRAAx] changeBase Q p m m A ≐ C)
    (kill : Γ ⊢[PRAAx] matrixPower Q m (horner H Q m A z d) j ≐ zero) :
    Γ ⊢[PRAAx] matrixPower p m (horner H p m C z d) j ≐ zero := by
  have eq := ipra_chain [← changeBase_matrixPower m (horner H Q m A z d) j hp hQ h,
    changeBase_eq Q p m m kill, changeBase_zero _ _ (le_trans Common.one_le_two hp)
      (le_trans Common.one_le_two hQ)]
  ipra_rw [changeBase_horner H m A z d hp hQ h,red] at eq using [subst_matrixPower,subst_horner]
  exact eq

#print axioms changeBase_matrixPower
#print axioms changeBase_hornerStep
#print axioms changeBase_horner
#print axioms reduce_power_annihilator

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
