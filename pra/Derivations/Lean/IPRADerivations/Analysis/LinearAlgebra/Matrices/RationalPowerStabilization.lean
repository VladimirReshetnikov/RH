import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankPlateau
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNestedSpans
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedRange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStableProjector

/-! # Stabilization of the image of a rational matrix power

Scan powers with exponents m+1 down to zero, so the column spaces grow.
A pause in rank gives a right factorization at consecutive exponents.
Iterating this factorization gives one from the square of the m-th power. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.Analysis.RationalStableProjector

open_ipra


open RationalCyclicAction
open RationalIdentityMetric (sym pivots)
open RationalImageProjector (image sectionMap)
open RationalIndependentColumns (fixes_right_mul)
open RationalMatrixAlgebra
open RationalTensorPower (span subst_span)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def width : PTm 2 := sndT (var 1)
private def stage : PTm 2 := power (fstT (var 1)) width (monus (succ width) (var 0))

private theorem width_at (A m i : PTm n) :
    Γ ⊢[PRAAx] inst2 width i (pairT A m) ≐ m := by
  ipra_eval! [width]

private theorem stage_at (A m i : PTm n) :
    Γ ⊢[PRAAx] inst2 stage i (pairT A m) ≐ power A m (monus (succ m) i) := by
  ipra_eval! [stage,width,subst_power,PTm.subst_monus]

theorem consecutive (A m : PTm n) :
    ∃ i j B : PTm n, (Γ ⊢[PRAAx] m ≐ i+j) ∧
      (Γ ⊢[PRAAx] matEq (matMul (power A m (succ j)) B m m m) (power A m j) m m) := by
  let i := RationalRankPlateau.index stage width (identityMat m) m (pairT A m)
  let j := monus m i
  have hi : Γ ⊢[PRAAx] le i m :=
    (RationalRankPlateau.index_spec stage width (pairT A m) (sym m) (pivots m)).andE₁
  have grow : Γ ⊢[PRAAx] matEq
      (matMul (span (inst2 stage (succ i) (pairT A m)) m (inst2 width (succ i) (pairT A m)))
        (inst2 stage i (pairT A m)) m m (inst2 width i (pairT A m)))
      (inst2 stage i (pairT A m)) m (inst2 width i (pairT A m)) := by
    ipra_rw [stage_at,stage_at,width_at,width_at,succ_monus_succ,Common.monus_succ_of_le hi,
      power_succ] using [subst_matEq,subst_matMul,subst_span,subst_power]
    have turn := commute_power j (A := A) (T := A) (m := m) (Γ := Γ) (matEq_refl _ _ _)
    exact ipra_chain matEq_trans [matMul_congr_right _ m m m turn,
      fixes_right_mul A m (image (power A m j) m (sym m) (pivots m)).andE₂.andE₂,matEq_symm turn]
  have fix : Γ ⊢[PRAAx] matEq
      (matMul (span (inst2 stage i (pairT A m)) m (inst2 width i (pairT A m)))
        (inst2 stage (succ i) (pairT A m)) m m (inst2 width (succ i) (pairT A m)))
      (inst2 stage (succ i) (pairT A m)) m (inst2 width (succ i) (pairT A m)) :=
    RationalRankPlateau.fixes_next stage width _ (sym m) (pivots m) grow
  let X := power A m (succ j)
  let Y := power A m j
  let C := sectionMap (identityMat m) X m m
  refine ⟨i,j,matMul C Y m m m,eq_add_of_le hi,?_⟩
  ipra_rw [stage_at,stage_at,width_at,width_at,succ_monus_succ,Common.monus_succ_of_le hi]
    at fix using [subst_matEq,subst_matMul,subst_span,subst_power]
  exact ipra_chain matEq_trans [matEq_symm (matMul_assoc X C Y m m m m),
    matMul_congr_left Y m m m (image X m (sym m) (pivots m)).andE₂.andE₁,fix]

theorem power_tail {A B m j : PTm n} (k : PTm n)
    (step : Γ ⊢[PRAAx] matEq (matMul (power A m (succ j)) B m m m) (power A m j) m m) :
    Γ ⊢[PRAAx] matEq (matMul (power A m (j+k)) (power B m k) m m m) (power A m j) m m := by
  ipra_binduct k using [subst_matEq,subst_matMul,subst_power]
  · ipra_rw [add_zero,power_zero] using [subst_matEq,subst_matMul,subst_power]
    exact matMul_id_right _ _ _
  · ipra_step [ih] with [step] using [subst_matEq,subst_matMul,subst_power]
    ipra_scope r sh Δ shifting [A,B,m,j]
    ipra_rw [add_succ,power_succ,power_succ] using [subst_matEq,subst_matMul,subst_power]
    ipra_rw [power_succ] at step using [subst_matEq,subst_matMul]
    have turn := commute_power r (A := B') (T := B') (m := m') (Γ := Δ) (matEq_refl _ _ _)
    let X := power A' m' (j'+r)
    let Y := power B' m' r
    exact ipra_chain matEq_trans [matMul_congr_right _ m' m' m' turn,
      matEq_symm (matMul_assoc _ Y B' m' m' m' m'),
      matMul_congr_left B' m' m' m' (matMul_assoc A' X Y m' m' m' m'),
      matMul_congr_left B' m' m' m' (matMul_congr_right A' m' m' m' ih),step]

theorem power_right (A m : PTm n) :
    let H := power A m m
    ∃ R : PTm n, Γ ⊢[PRAAx] matEq H (matMul (matMul H H m m m) R m m m) m m := by
  obtain ⟨i,j,B,e,step⟩ := consecutive (Γ := Γ) A m
  let R := power B m m
  have a : Γ ⊢[PRAAx] power A m m ≐ power A m (i+j) := by
    ipra_congr_app power [.eqRefl A,.eqRefl m,e] using [subst_power]
  have b : Γ ⊢[PRAAx] power A m (m+m) ≐ power A m (i+(j+m)) := by
    ipra_congr_app power [.eqRefl A,.eqRefl m,
      (congrAdd e (.eqRefl m)).eqTrans (add_assoc _ _ _)] using [subst_power]
  exact ⟨R,matEq_symm (ipra_chain matEq_trans [
    matMul_congr_left R m m m (matEq_symm (power_add A m m m)),
    matMul_congr_left R m m m (matEq_of_eq b),
    matMul_congr_left R m m m (power_add A m i (j+m)),matMul_assoc _ _ R m m m m,
    matMul_congr_right _ m m m (power_tail m step),matEq_symm (power_add A m i j),
    matEq_of_eq a.eqSymm])⟩

#print axioms consecutive
#print axioms power_tail
#print axioms power_right

end LeanProofs.IPRA.Analysis.RationalStableProjector
