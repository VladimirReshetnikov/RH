import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierDriftFactorization
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierGridRate

/-! The derivative sum on the native Fourier grid is exactly the linear
combination of the zeroth and first rational moment quadratures. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierMomentGrid

open_ipra
open GaussianCompactRiemannName
  (field1 field2 field3 field4 field1_at field2_at field3_at field4_at subst_field1 subst_field2 subst_field3 subst_field4)
open GaussianCoefficientNameBounds (unit)
open GaussianEulerIntegrandName (decayPoint subst_decayPoint)
open GaussianFourierDriftFactorization (weighted_drift)
open GaussianFourierGridRate (panels precision scheduled_fourier_integration_by_parts)
open GaussianFourierGridTelescope (gridData gridBody grid_at parameters subst_gridData)
open GaussianFourierPhasePoint (point subst_point)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply sum_congr_bounded)
open GaussianRationalHorner (qadd qmul subst_qmul positive_product)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalRiemannRefinement (leftSum)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open QSumTactics (qsum_compile_add qsum_read_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstBody (negative : Bool) : PTm 2 :=
  let x := var 1
  qmul (fraction (field2 x*field1 x+field3 x*var 0) (field4 x*field1 x))
    (inst2 (gridBody false negative) (var 0) x)

theorem first_at (negative : Bool) (i p R k b a C E N c d : PTm n) :
    let x := gridData p R k b a C E N c d
    Γ ⊢[PRAAx] inst2 (firstBody negative) i x ≐
      qmul (fraction (a*N+C*i) (E*N)) (inst2 (gridBody false negative) i x) := by
  intro x
  let u := parameters R k b c d C
  have n' : Γ ⊢[PRAAx] field1 x ≐ N := field1_at p N a C E u
  have a' : Γ ⊢[PRAAx] field2 x ≐ a := field2_at p N a C E u
  have c' : Γ ⊢[PRAAx] field3 x ≐ C := field3_at p N a C E u
  have e' : Γ ⊢[PRAAx] field4 x ≐ E := field4_at p N a C E u
  change Γ ⊢[PRAAx] Syn.subst ![i, x] (firstBody negative) ≐ _
  simp only [firstBody, subst_qmul, subst_fraction, subst_inst2, PTm.subst_mul, PTm.subst_add,
    subst_field1, subst_field2, subst_field3, subst_field4, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine qmul_congr ?_ (.eqRefl (inst2 (gridBody false negative) i x))
  ipra_congr (fraction (var 0) (var 1) : PTm 2)
    with [congrAdd (congrMul a' n') (congrMul c' (.eqRefl i)), congrMul e' n'] using [subst_fraction]

def zeroMoment (negative : Bool) (p R k b a C E N c d : PTm n) : PTm n :=
  leftSum (gridBody false negative) N (gridData p R k b a C E N c d) C E

def firstMoment (negative : Bool) (p R k b a C E N c d : PTm n) : PTm n :=
  leftSum (firstBody negative) N (gridData p R k b a C E N c d) C E

private theorem weighted_row (negative : Bool) (i p R k b a C E N c d : PTm n)
    (hB : Γ ⊢[PRAAx] le one (E*N)) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) :
    let x := gridData p R k b a C E N c d
    let panel := fraction C (E*N)
    let v := point negative k b
    let α := decayPoint (two*c) d
    Γ ⊢[PRAAx] inst2 (gridBody true negative) i x ≐
      qadd (qmul (qmul v panel) (inst2 (gridBody false negative) i x))
        (qmul (qmul α panel) (inst2 (firstBody negative) i x)) := by
  intro x panel v α
  let A := a*N+C*i
  let B := E*N
  let W := GaussianFourierProductCell.observation negative p R k b A B c d
  have row := grid_at (Γ := Γ) true negative i p R k b a C E N c d
  have value : Γ ⊢[PRAAx] inst2 (gridBody false negative) i x ≐ W :=
    grid_at false negative i p R k b a C E N c d
  have moment := (first_at (Γ := Γ) negative i p R k b a C E N c d).eqTrans
    (qmul_congr (.eqRefl (fraction A B)) value)
  have drift := weighted_drift negative W A B C k b c d hB hb hd
  have zero := (qmul_associative v panel W).eqSymm.eqTrans (qmul_congr (.eqRefl _) value.eqSymm)
  have first := (qmul_associative α panel (qmul (fraction A B) W)).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) moment.eqSymm)
  exact row.eqTrans (drift.eqTrans (GaussianRationalSyntheticDivision.qadd_congr zero first))

/-- There is no discretization or rounding loss in separating the two
moments of the derivative sum. -/
theorem derivative_sum_moments (negative : Bool) (p R k b a C E N c d : PTm n)
    (hB : Γ ⊢[PRAAx] le one (E*N)) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] sum (gridBody true negative) N (gridData p R k b a C E N c d) ≐
      qadd (qmul (point negative k b) (zeroMoment negative p R k b a C E N c d))
        (qmul (decayPoint (two*c) d) (firstMoment negative p R k b a C E N c d)) := by
  let x := gridData p R k b a C E N c d
  let panel := fraction C (E*N)
  let v := point negative k b
  let α := decayPoint (two*c) d
  let f := gridBody false negative
  let g := firstBody negative
  have h₀ := (qmul_associative (Γ := Γ) v panel (sum f N x)).eqSymm.eqTrans
    (sum_multiply f (qmul v panel) N x).eqSymm
  have h₁ := (qmul_associative (Γ := Γ) α panel (sum g N x)).eqSymm.eqTrans
    (sum_multiply g (qmul α panel) N x).eqSymm
  have combo := qsum_compile_add (multiplyBody f) (multiplyBody g) N (pairT (qmul v panel) x)
    (pairT (qmul α panel) x) h₀ h₁
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ N x _ ?_).eqTrans combo.eqSymm
  ipra_enter [_live] with [hB, hb, hd] using [x, panel, v, α, subst_gridData, subst_pairT, subst_qmul,
    subst_fraction, subst_point, subst_decayPoint, PTm.subst_mul, two, one, PTm.subst_succ, PTm.subst_zero]
  let sh (r : PTm n) := Syn.shift r
  let x' := gridData (sh p) (sh R) (sh k) (sh b) (sh a) (sh C) (sh E) (sh N) (sh c) (sh d)
  let panel' := fraction (sh C) (sh E*sh N)
  let v' := point negative (sh k) (sh b)
  let α' := decayPoint (two*sh c) (sh d)
  have row := weighted_row negative (var 0) (sh p) (sh R) (sh k) (sh b) (sh a) (sh C) (sh E) (sh N)
    (sh c) (sh d) hB hb hd
  have read := qsum_read_add (Γ := lt (var 0) (sh N) :: Γ.map Fm.shift) (multiplyBody f) (multiplyBody g) (var 0) (pairT (qmul v' panel') x') (pairT (qmul α' panel') x')
    (multiply_body_at f (qmul v' panel') (var 0) x') (multiply_body_at g (qmul α' panel') (var 0) x')
  simpa only [f, g, sh, x', panel', v', α', Syn.shift] using row.eqTrans read.eqSymm

/-- A prescribed rational mesh and precision relate the endpoint
difference to the two literal Fourier moment quadratures. -/
theorem scheduled_fourier_moments (negative : Bool) (s R k b a C E c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le one a) (hC : Γ ⊢[PRAAx] le one C)
    (hE : Γ ⊢[PRAAx] le one E) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (phaseCap : Γ ⊢[PRAAx] le (k*(a+C)) (R*(b*E))) :
    let N := panels s R k b a C E c d
    let p := precision s R N
    let x := gridData p R k b a C E N c d
    let f := gridBody false negative
    Γ ⊢[PRAAx] distanceBounded (qsub (inst2 f N x) (inst2 f zero x))
      (qadd (qmul (point negative k b) (zeroMoment negative p R k b a C E N c d))
        (qmul (decayPoint (two*c) d) (firstMoment negative p R k b a C E N c d))) one (unit s) := by
  intro N p x f
  have hN : Γ ⊢[PRAAx] le one N := le_add_right one _
  exact distance_congr (.eqRefl _) (derivative_sum_moments negative p R k b a C E N c d
    (positive_product _ _ hE hN) hb hd) (.eqRefl _) (.eqRefl _)
    (scheduled_fourier_integration_by_parts negative s R k b a C E c d hR hb ha hC hE hc hd phaseCap)

#print axioms derivative_sum_moments
#print axioms scheduled_fourier_moments

end LeanProofs.IPRA.Analysis.GaussianFourierMomentGrid
