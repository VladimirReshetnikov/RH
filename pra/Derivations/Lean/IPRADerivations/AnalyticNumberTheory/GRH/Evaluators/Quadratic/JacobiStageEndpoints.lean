import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiTensorEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CrtResidueAssociated

/-!
# Endpoints of the exact Jacobi energy stages

With processed product one, the single remaining transform is the full
transform. With remaining product one, the residual energy is just the
norm of the original input. The same literal input body is used at both
endpoints.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageEndpoints

open_ipra
open JacobiTransformData (row row_at transform coordinates slice slice_at)
open JacobiTransformEnergy (outputSquare outputBody output_body_at outputEnergy energy_congr_input)
open JacobiTensorEnergy (residualRows residualEnergy residual_row_at)
open CrtResidueDecode (decode decode_residues subst_decode)
open CrtResidueAssociated (decode_one_right)
open JacobiGramColumn (character)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem toZ_transform_one (f : ZB) (x : PTm n) :
    ZT.toZ Γ (transform f one zero x) = ZT.toZ Γ (f.val zero x) := by
  have singleton : ZT.toZ Γ (transform f one zero x) = ZT.toZ Γ ((row f).val zero (pairT zero (pairT one x))) := by
    simp only [transform, ZB.toZ_sum, ZB.toZ_val]
    rw [natEq (sum_singleton (Γ := Γ) (row f).pos (pairT zero (pairT one x))),
      natEq (sum_singleton (Γ := Γ) (row f).neg (pairT zero (pairT one x)))]
  have unit := JacobiCharacter.one_parts (Γ := Γ) (zero+zero)
  have value : ZT.toZ Γ (character one (zero+zero)) = 1 := by
    simp only [ZT.toZ, natEq unit.andE₁, natEq unit.andE₂, one, Q.mk_one, Q.mk_zero, map_zero, map_one, sub_zero]
  rw [singleton, row_at, ZT.toZ_mul, value]
  ring

private theorem energy_one (f : ZB) (x : PTm n) :
    Γ ⊢[PRAAx] outputEnergy f one x ≐ zabs (f.val zero x)*zabs (f.val zero x) := by
  have read := zabs_congr (toZ_transform_one (Γ := Γ) f x)
  exact (sum_singleton (outputBody f) (pairT one x)).eqTrans
    ((output_body_at f one zero x).eqTrans (congrMul read read))

/-- A trivial remaining product leaves exactly the input's squared norm. -/
theorem stage_terminal (f : ZB) (H x : PTm n) :
    Γ ⊢[PRAAx] residualEnergy f H one x ≐ JacobiPrimeEnergy.inputEnergy f H x := by
  let data := pairT one (pairT (pairT H one) x)
  let target := zabs (⟨f.pos, f.neg⟩ : ZT 2) * zabs (⟨f.pos, f.neg⟩ : ZT 2)
  refine sum_congr_bounded (residualRows f) target data x H ?_
  ipra_enter [_ha] using [data]
  let A := Syn.shift H
  let X := Syn.shift x
  let a : PTm (n+1) := var 0
  let Δ := lt a A :: Γ.map Fm.shift
  have sliceRead := slice_at (Γ := Δ) f A one a zero X
  have point := decode_one_right (Γ := Δ) A a zero
  have same : ZT.toZ Δ ((slice f).val zero (coordinates A one a X)) = ZT.toZ Δ (f.val a X) :=
    ZT.toZ_eq (congrAdd (sliceRead.andE₁.eqTrans (congrInst2 f.pos point (.eqRefl X)))
      (sliceRead.andE₂.eqTrans (congrInst2 f.neg point (.eqRefl X))).eqSymm)
  have read := zabs_congr same
  have term : inst2 target a X = zabs (f.val a X) * zabs (f.val a X) := by
    simp only [target, ZB.val, inst2, zabs, ad, PTm.subst_mul, PTm.subst_add, PTm.subst_monus]
  change Δ ⊢[PRAAx] inst2 (residualRows f) a (pairT one (pairT (pairT A one) X)) ≐ inst2 target a X
  rw [term]
  exact (residual_row_at f A one a X).eqTrans ((energy_one (slice f) (coordinates A one a X)).eqTrans (congrMul read read))

/-- Starting with processed product one gives the original complete transform norm. -/
theorem stage_initial (f : ZB) (m x : PTm n) (hM : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] residualEnergy f one m x ≐ outputEnergy f m x := by
  have posM := Common.pos_of_two_le hM
  let original := coordinates one m zero x
  refine (sum_singleton (residualRows f) (pairT m (pairT (pairT one m) x))).eqTrans
    ((residual_row_at f one m zero x).eqTrans (energy_congr_input (slice f) f m original x ?_))
  ipra_enter [hi] with [hM, posM] using [original, coordinates, ZB.val, ZT.subst]
  let i : PTm (n+1) := var 0
  let M := Syn.shift m
  let X := Syn.shift x
  let Δ := lt i M :: Γ.map Fm.shift
  have hOne : Δ ⊢[PRAAx] (one : PTm (n+1)) ≐ succ (pred one) := Common.succ_pos zero
  have unit : Δ ⊢[PRAAx] gcd one M ≐ one := LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue.gcd_one_left M
  have valid := lt_congr (.eqRefl i) (one_mul M).eqSymm hi
  have represented := decode_residues one M i hOne hM unit valid
  have link : Δ ⊢[PRAAx] decode one M zero i ≐ decode one M (rem i one) (rem i M) := by
    ipra_congr (decode (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl one, .eqRefl M, (LeanProofs.IPRA.AnalyticNumberTheory.Euler.rem_one i).eqSymm,
        (Division.div_mod_of_lt posM hi).andE₂.eqSymm] using [subst_decode, Δ, i, M, Syn.shift]
  have same := link.eqTrans represented
  have fromSlice := slice_at (Γ := Δ) f one M zero i X
  exact congrAdd (fromSlice.andE₁.eqTrans (congrInst2 f.pos same (.eqRefl X)))
    (fromSlice.andE₂.eqTrans (congrInst2 f.neg same (.eqRefl X))).eqSymm

#print axioms stage_terminal
#print axioms stage_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageEndpoints
