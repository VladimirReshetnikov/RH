import IPRADerivations.Algebra.DividedPowers.TableCoefficient
import IPRADerivations.Algebra.DividedPowers.TableShift

/-! # A quadratic fixed point at a nilpotent coefficient

Starting with zero, iterate U ↦ B + r U². The difference between
successive iterates is divisible by rⁱ after i steps. Store the
quotient alongside the iterate so that induction on this identity
is quantifier free, even when r is a zero divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def start : PTm 1 :=
  let qF := fstT (fstT (var 0))
  pairT (coeffZero (fstT qF) (sndT qF)) (sndT (sndT (var 0)))

private def step : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let RS := sndT (fstT (var 2))
  let rB := sndT (var 2)
  let add := coeffAdd (fstT qF) (sndT qF)
  let mul := coeffMul (fstT qF) (sndT qF) (fstT RS) (sndT RS)
  let u := fstT (var 1)
  let v := add (sndT rB) (mul (fstT rB) (mul u u))
  pairT v (mul (add v u) (sndT (var 1)))

private def state (q F R S r B i : PTm n) :=
  ap2 (rec2 start step) i (productData q F R S r B)
omit [Coefficients] in
ipra_subst state [subst_ap2,subst_productData]

def quadraticIterate (q F R S r B i : PTm n) := fstT (state q F R S r B i)
omit [Coefficients] in
ipra_subst quadraticIterate [subst_state]

private def witness (q F R S r B i : PTm n) := sndT (state q F R S r B i)
omit [Coefficients] in
ipra_subst witness [subst_state]

private theorem state_zero (q F R S r B : PTm n) :
    Γ ⊢[PRAAx] state q F R S r B zero ≐ pairT (coeffZero q F) B := by
  refine (rec2_zero start step _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 start (productData q F R S r B) ≐ _
  ipra_eval [inst1,start,productData,subst_coeffZero]

private theorem state_succ (q F R S r B i : PTm n) :
    let u := quadraticIterate q F R S r B i
    let w := witness q F R S r B i
    let mul := coeffMul q F R S
    let v := coeffAdd q F B (mul r (mul u u))
    Γ ⊢[PRAAx] state q F R S r B (succ i) ≐ pairT v (mul (coeffAdd q F v u) w) := by
  dsimp only
  refine (rec2_succ start step i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 step i (state q F R S r B i) (productData q F R S r B) ≐ _
  ipra_eval [step,productData,quadraticIterate,witness,subst_coeffAdd,subst_coeffMul]

theorem quadratic_iterate_succ (q F R S r B i : PTm n) :
    let u := quadraticIterate q F R S r B i
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] quadraticIterate q F R S r B (succ i) ≐ coeffAdd q F B (mul r (mul u u)) :=
  (state_succ _ _ _ _ _ _ _).fstE

private theorem witness_succ (q F R S r B i : PTm n) :
    let u := quadraticIterate q F R S r B
    Γ ⊢[PRAAx] witness q F R S r B (succ i) ≐
      coeffMul q F R S (coeffAdd q F (u (succ i)) (u i)) (witness q F R S r B i) :=
  (state_succ _ _ _ _ _ _ _).sndE.eqTrans
    (mul_pair_congr _ _ _ _ (sum_congr _ _ (quadratic_iterate_succ _ _ _ _ _ _ _).eqSymm
      (.eqRefl _)) (.eqRefl _))

variable [ModularCoefficients] (c : TableContext Γ)

theorem constant_quadratic_succ (r B i : PTm n) :
    let u := quadraticIterate c.q c.F c.R c.S r B
    constantTable c (u (succ i)) =
      constantTable c B + constantTable c r * constantTable c (u i) ^ 2 := by
  dsimp only
  rw [constant_table_congr c (quadratic_iterate_succ _ _ _ _ _ _ _),
    constant_table_add, constant_table_mul, constant_table_mul, _root_.pow_two]

private def gap (r B i : PTm n) :=
  let u := quadraticIterate c.q c.F c.R c.S r B
  let w := witness c.q c.F c.R c.S r B
  constantTable c (u (succ i)) = constantTable c (u i) +
    constantTable c (coeffPower c.q c.F c.R c.S r i) * constantTable c (w i)

private theorem gap_zero (r B : PTm n) : gap c r B zero := by
  unfold gap
  dsimp only
  rw [constant_quadratic_succ]
  unfold quadraticIterate witness
  rw [constant_table_congr c (state_zero _ _ _ _ _ _).fstE,
    constant_table_zero, constant_table_congr c (coeff_power_zero _ _ _ _ _), constant_table_one,
    constant_table_congr c (state_zero _ _ _ _ _ _).sndE]
  ring

private theorem gap_step (r B i : PTm n) (ih : gap c r B i) : gap c r B (succ i) := by
  unfold gap at *
  dsimp only at ih ⊢
  rw [constant_quadratic_succ, constant_table_congr c (coeff_power_succ _ _ _ _ _ _),
    constant_table_mul, constant_table_congr c (witness_succ _ _ _ _ _ _ _),
    constant_table_mul, constant_table_add]
  have eq := constant_quadratic_succ c r B i
  dsimp only at eq
  rw [ih] at eq ⊢
  rw [eq_sub_iff_add_eq.mpr eq.symm]
  ring

private theorem gap_iff (r B i : PTm n) :
    let u := quadraticIterate c.q c.F c.R c.S r B
    let w := witness c.q c.F c.R c.S r B
    gap c r B i ↔ constantTable c (u (succ i)) = constantTable c
      (coeffAdd c.q c.F (u i) (coeffMul c.q c.F c.R c.S
        (coeffPower c.q c.F c.R c.S r i) (w i))) := by
  dsimp only
  rw [constant_table_add,constant_table_mul]
  rfl

private theorem gap_all (r B i : PTm n) : gap c r B i := by
  apply (gap_iff c r B i).2
  unfold constantTable
  rw [of_table_eq]
  unfold reduceTable
  ipra_induct_upto i using [subst_jetAct,subst_coeffUnit,subst_jetConst,subst_coeffAdd,
    subst_coeffMul,subst_coeffPower,subst_quadraticIterate,subst_witness]
  · exact (of_table_eq c).1 ((gap_iff c r B zero).1 (gap_zero c r B))
  · ipra_step [ih,_hi] using [subst_jetAct,subst_coeffUnit,subst_jetConst,subst_coeffAdd,
      subst_coeffMul,subst_coeffPower,subst_quadraticIterate,subst_witness,Syn.shift]
    exact (of_table_eq (shifted c _ _)).1 ((gap_iff _ (Syn.shift r) (Syn.shift B) _).1
      (gap_step _ _ _ (var 0) ((gap_iff _ _ _ _).2 ((of_table_eq _).2 ih))))

theorem quadratic_fixed_point (r B i : PTm n)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S r i ≐ coeffZero c.q c.F) :
    let U := constantTable c (quadraticIterate c.q c.F c.R c.S r B i)
    U = constantTable c B + constantTable c r * U ^ 2 := by
  have eq := gap_all c r B i
  unfold gap at eq
  dsimp only at eq
  rw [constant_quadratic_succ, constant_table_congr c nil, constant_table_zero] at eq
  refine Eq.trans ?_ eq.symm
  ring

#print axioms subst_quadraticIterate
#print axioms quadratic_iterate_succ
#print axioms constant_quadratic_succ
#print axioms quadratic_fixed_point

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
