import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticOrthogonality
import IPRADerivations.Foundations.SingleIndexSums
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.SumSplit
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Complete Legendre correlation at an odd prime

On the residues modulo a prime, the map sending nonzero `x` to `h/x` and
zero to zero is an involution for a nonzero shift `h`. For nonzero `x`,
the product of the Legendre values at `x` and `x+h` equals the value at
`1+h/x`. The zero residue accounts for the correction of one.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LegendreCorrelation

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (res res_spec res_lt res_cop res_unique)
open LeanProofs.IPRA.AnalyticNumberTheory.GcdFiber (eqb_iff)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem rem_lt')
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_self' eq_one_of_coprime_dvd gcd_comm_one)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Foundations.BoundedFormulas (sg_of_zero)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.Signum (sg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem gcd_subst {m : ℕ} (σ : Fin n → PTm m) (x p : PTm n) :
    Syn.subst σ (gcd x p) = gcd (Syn.subst σ x) (Syn.subst σ p) := by
  simp only [gcd, subst_ex2, PTm.subst_succ]

private theorem unit_of_small (p x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hx : Γ ⊢[PRAAx] lt x p) (positive : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] gcd x p ≐ one := by
  have pos := Common.pos_of_one_le positive
  have unit := qo_unit_succ (y := pred x) hp (lt_congr pos (.eqRefl _) hx)
  exact (congrGcd pos (.eqRefl p)).eqTrans unit

private theorem not_unit_at_zero (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] neg (gcd zero p ≐ one) := by
  refine .impI ?_
  have pos : (gcd zero p ≐ one) :: Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_two_le hp.wk
  have hg := gcd_comm_one pos Prf.hyp0
  have pOne := eq_one_of_coprime_dvd pos hg (dvd_congr_left pos.eqSymm (dvd_zero (pred p)))
  exact lt_irrefl one _ (lt_congr (.eqRefl one) pOne hp.wk)

/-- Inversion with numerator `h`, extended by zero at zero. -/
def scaledInverse (p h x : PTm n) : PTm n := sg x * res x p h

@[simp] theorem subst_scaledInverse {m : ℕ} (σ : Fin n → PTm m) (p h x : PTm n) :
    Syn.subst σ (scaledInverse p h x) = scaledInverse (Syn.subst σ p) (Syn.subst σ h) (Syn.subst σ x) := by
  simp only [scaledInverse, res, PowerResidue.inv, PowerResidue.bC, PowerResidue.bS, PowerResidue.bT,
    gcd_subst, subst_eqb, subst_ap2, Bezout.subst_cur, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    PTm.subst_pred, one, PTm.subst_zero, PTm.subst_succ, sg, rem]

private theorem scaled_zero (p h x : PTm n) (hx : Γ ⊢[PRAAx] x ≐ zero) :
    Γ ⊢[PRAAx] scaledInverse p h x ≐ zero :=
  mul_eq_zero_of_left (sg_of_zero hx)

private theorem scaled_positive (p h x : PTm n) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] scaledInverse p h x ≐ res x p h :=
  (congrMul (Common.sg_of_one_le hx) (.eqRefl _)).eqTrans (one_mul _)

theorem scaled_inverse_lt (p h x : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (scaledInverse p h x) p := by
  ipra_rcases (eq_or_ne x zero) as zeroX | nonzero with [hp]
  · ipra_rw [scaled_zero p h x zeroX]
    exact le_trans Common.one_le_two hp
  · ipra_rw [scaled_positive p h x (LeanProofs.IPRA.OrderTactics.one_le_of_ne_zero nonzero)]
    exact res_lt hp

/-- Multiplying by a fixed unit after inversion gives a self-inverse map. -/
theorem scaled_inverse_twice (p h x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hh : Γ ⊢[PRAAx] gcd h p ≐ one) (hx : Γ ⊢[PRAAx] lt x p) :
    Γ ⊢[PRAAx] scaledInverse p h (scaledInverse p h x) ≐ x := by
  ipra_rcases (eq_or_ne x zero) as zeroX | nonzero with [hp, hh, hx]
  · exact (scaled_zero p h _ (scaled_zero p h x zeroX)).eqTrans zeroX.eqSymm
  · let Δ := neg (x ≐ zero) :: Γ
    have hp2 := hp.andE₁
    have positive := LeanProofs.IPRA.OrderTactics.one_le_of_ne_zero nonzero
    have unitX := unit_of_small p x hp hx positive
    have read := scaled_positive p h x positive
    have unit : Δ ⊢[PRAAx] gcd (scaledInverse p h x) p ≐ one := by ipra_rw [read, res_cop hp2 unitX hh]
    have positiveY : Δ ⊢[PRAAx] le one (scaledInverse p h x) := by
      refine LeanProofs.IPRA.OrderTactics.one_le_of_ne_zero (.impI ?_)
      exact .impE (not_unit_at_zero p hp2.wk) ((congrGcd Prf.hyp0 (.eqRefl p)).eqSymm.eqTrans unit.wk)
    have product : Δ ⊢[PRAAx] rem (scaledInverse p h x*x) p ≐ rem h p := by
      ipra_rw [read, mul_comm, res_spec hp2 unitX]
    ipra_rw [scaled_positive p h _ positiveY, ← res_unique hp2 unit hx product]

private theorem character_remainder (p x : PTm n) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] (inst2 quadP (rem x p) p ≐ inst2 quadP x p) ⋏
      (inst2 quadM (rem x p) p ≐ inst2 quadM x p) := by
  rw [inst2_quadP, inst2_quadP, inst2_quadM, inst2_quadM]
  have g := Common.congrEqb (gcd_rem hp x) (.eqRefl one)
  have b := qc_rb_rem x hp
  exact .andI (congrMul g b) (congrMul g (congrMonus (.eqRefl _) b))

private theorem character_zero (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] (inst2 quadP zero p ≐ zero) ⋏ (inst2 quadM zero p ≐ zero) := by
  rw [inst2_quadP, inst2_quadM]
  exact .andI (mul_eq_zero_of_left (eqb_of_ne (not_unit_at_zero p hp)))
    (mul_eq_zero_of_left (eqb_of_ne (not_unit_at_zero p hp)))

private theorem character_one (p : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] (inst2 quadP one p ≐ one) ⋏ (inst2 quadM one p ≐ zero) := by
  have reduction := character_remainder p one (Common.pos_of_two_le hp.andE₁)
  exact .andI (reduction.andE₁.eqSymm.eqTrans (quad_oneP hp))
    (reduction.andE₂.eqSymm.eqTrans (quad_oneM hp))

private theorem character_square (p x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt x p) (unit : Γ ⊢[PRAAx] gcd x p ≐ one) :
    let r := rem (x*x) p
    Γ ⊢[PRAAx] (inst2 quadP r p ≐ one) ⋏ (inst2 quadM r p ≐ zero) := by
  intro r
  rw [inst2_quadP, inst2_quadM]
  have pos := Common.pos_of_two_le hp
  have u := eqb_of_eq (qc_unit_mul pos unit unit)
  have b := qc_rb_of_sq hx (Division.rem_idempotent (x := x*x) pos).eqSymm
  exact .andI ((congrMul u b).eqTrans (one_mul one))
    (mul_eq_zero_of_right ((congrMonus (.eqRefl _) b).eqTrans (monus_self one)))

/-- The positive part of the product of two Legendre values. -/
def productPositive (p x y : PTm n) : PTm n :=
  inst2 quadP x p*inst2 quadP y p+inst2 quadM x p*inst2 quadM y p

/-- The negative part of the product of two Legendre values. -/
def productNegative (p x y : PTm n) : PTm n :=
  inst2 quadP x p*inst2 quadM y p+inst2 quadM x p*inst2 quadP y p

ipra_subst productPositive
ipra_subst productNegative

/-- The positive part of the product of two shifted Legendre values. -/
def correlationPos (p h x : PTm n) : PTm n := productPositive p x (x+h)

/-- The negative part of the product of two shifted Legendre values. -/
def correlationNeg (p h x : PTm n) : PTm n := productNegative p x (x+h)

ipra_subst correlationPos
ipra_subst correlationNeg

private theorem positive_row (p h x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (odd : Γ ⊢[PRAAx] par p ≐ one)
    (hx : Γ ⊢[PRAAx] lt x p) (positive : Γ ⊢[PRAAx] le one x) :
    let y := succ (scaledInverse p h x)
    Γ ⊢[PRAAx] (correlationPos p h x ≐ inst2 quadP y p) ⋏
      (correlationNeg p h x ≐ inst2 quadM y p) := by
  intro y
  let r := rem (x*x) p
  have hp2 := hp.andE₁
  have pos := Common.pos_of_two_le hp2
  have unit := unit_of_small p x hp hx positive
  have root : Γ ⊢[PRAAx] rem (x*scaledInverse p h x) p ≐ rem h p := by
    ipra_rw [scaled_positive p h x positive, res_spec hp2 unit]
  have shift : Γ ⊢[PRAAx] rem (x+h) p ≐ rem (x*y) p :=
    (rem_add_congr pos (.eqRefl (rem x p)) root.eqSymm).eqTrans
      (congrAp2 remF (by
        dsimp only [y]
        ipra_ring) (.eqRefl p))
  have products : Γ ⊢[PRAAx] rem (x*(x+h)) p ≐ rem (r*y) p :=
    (rem_mul_congr_both pos (.eqRefl (rem x p)) shift).eqTrans
      ((congrAp2 remF (mul_assoc x x y).eqSymm (.eqRefl p)).eqTrans
        (rem_mul_congr_both pos (Division.rem_idempotent (x := x*x) pos).eqSymm (.eqRefl (rem y p))))
  have here := character_square p x hp2 hx unit
  unfold correlationPos correlationNeg productPositive productNegative
  ipra_split
  · ipra_rw! [← qc_quad_mul_atP hp odd, products, qc_quad_mul_atP hp odd, here.andE₁, here.andE₂]
  · ipra_rw! [← qc_quad_mul_atM hp odd, products, qc_quad_mul_atM hp odd, here.andE₁, here.andE₂]

/-- The complete row relation, including the exceptional positive correction at zero. -/
theorem correlation_row (p h x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (odd : Γ ⊢[PRAAx] par p ≐ one) (hx : Γ ⊢[PRAAx] lt x p) :
    let y := succ (scaledInverse p h x)
    Γ ⊢[PRAAx] ((correlationPos p h x+eqb x zero) ≐ inst2 quadP y p) ⋏
      (correlationNeg p h x ≐ inst2 quadM y p) := by
  intro y
  ipra_rcases (eq_or_ne x zero) as zeroX | nonzero with [hp, odd, hx]
  · let Δ := (x ≐ zero) :: Γ
    have atZero := character_zero p hp.andE₁
    have atOne := character_one p hp
    have im : Δ ⊢[PRAAx] y ≐ one := by
      dsimp only [y]
      ipra_rw [scaled_zero p h x zeroX]
    unfold correlationPos correlationNeg productPositive productNegative
    ipra_split
    · ipra_rw! [eqb_of_eq zeroX, zeroX, atZero.andE₁, atZero.andE₂, im, atOne.andE₁]
    · ipra_rw! [zeroX, atZero.andE₁, atZero.andE₂, im, atOne.andE₂]
  · have row := positive_row p h x hp odd hx (LeanProofs.IPRA.OrderTactics.one_le_of_ne_zero nonzero)
    ipra_split
    · ipra_rw! [eqb_of_ne nonzero, row.andE₁]
    · exact row.andE₂

private def inverseBody : PTm 2 := scaledInverse (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem inverse_body_at (p h x : PTm n) :
    Γ ⊢[PRAAx] inst2 inverseBody x (pairT p h) ≐ scaledInverse p h x := by
  ipra_eval [inverseBody]

private def shiftedCharacter (f : PTm 2) : PTm 2 := inst2 f (succ (var 0)) (fstT (var 1))

private theorem shifted_character_at (f : PTm 2) (p h x : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftedCharacter f) x (pairT p h) ≐ inst2 f (succ x) p := by
  ipra_eval! [shiftedCharacter]

private theorem inverse_substitution (f : PTm 2) (p h : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hh : Γ ⊢[PRAAx] gcd h p ≐ one)
    (atZero : Γ ⊢[PRAAx] inst2 f zero p ≐ zero) (atEnd : Γ ⊢[PRAAx] inst2 f p p ≐ zero) :
    Γ ⊢[PRAAx] ap2 (sumF (Permutation.FS (shiftedCharacter f) inverseBody)) p (pairT p h) ≐
      ap2 (sumF f) p p := by
  let data := pairT p h
  have hp2 := hp.andE₁
  have range : Γ ⊢[PRAAx] Permutation.rangeAll inverseBody p data := by
    unfold Permutation.rangeAll
    ipra_enter with [hp2] using [data]
    ipra_rw [inverse_body_at]
    exact scaled_inverse_lt _ _ _ hp2
  have hh' : Γ.map Fm.shift ⊢[PRAAx] gcd (Syn.shift h) (Syn.shift p) ≐ one := by
    simpa only [Fm.shift, Fm.subst_eq, Syn.shift, gcd_subst, one, PTm.subst_succ, PTm.subst_zero] using hh.shift
  have ret : Γ ⊢[PRAAx] Permutation.retAll inverseBody inverseBody p data := by
    unfold Permutation.retAll
    ipra_enter [hx] with [hp] using [data, Fermat.subst_prime]
    ipra_rw* [inverse_body_at]
    exact scaled_inverse_twice _ _ _ hp hh'.wk hx
  have inv : Γ ⊢[PRAAx] Permutation.invAll inverseBody inverseBody p data :=
    .allI (.impI (.andI range.allOpen.wk (ret.allOpen.wk.impE Prf.hyp0)))
  have first := Totatives.sum_perm (f := shiftedCharacter f) range inv ret
  have second : Γ ⊢[PRAAx] ap2 (sumF (shiftedCharacter f)) p data ≐ ap2 (sumF (shiftBody f)) p p := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [_hi] using [data]
    rw [inst2_shiftBody]
    exact shifted_character_at f _ _ _
  have third : Γ ⊢[PRAAx] ap2 (sumF (shiftBody f)) p p ≐ ap2 (sumF f) p p := by
    ipra_lc natEq (sum_shift_balance (Γ := Γ) f p p) - natEq atZero + natEq atEnd
  exact first.eqTrans (second.eqTrans third)

private abbrev posBody : PTm 2 := correlationPos (fstT (var 1)) (sndT (var 1)) (var 0)
private abbrev negBody : PTm 2 := correlationNeg (fstT (var 1)) (sndT (var 1)) (var 0)
private abbrev delta : PTm 2 := eqb (var 0) zero

private theorem delta_body_at (data x : PTm n) : Γ ⊢[PRAAx] inst2 delta x data ≐ eqb x zero := by
  ipra_eval

/-- Sum of the positive parts of the products of the shifted Legendre values. -/
def correlationPositive (p h : PTm n) : PTm n := ap2 (sumF posBody) p (pairT p h)

/-- Sum of the negative parts of the products of the shifted Legendre values. -/
def correlationNegative (p h : PTm n) : PTm n := ap2 (sumF negBody) p (pairT p h)

private theorem pos_body_at (p h x : PTm n) :
    Γ ⊢[PRAAx] inst2 posBody x (pairT p h) ≐ correlationPos p h x := by
  ipra_eval

private theorem neg_body_at (p h x : PTm n) :
    Γ ⊢[PRAAx] inst2 negBody x (pairT p h) ≐ correlationNeg p h x := by
  ipra_eval

private theorem delta_sum (p h : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] ap2 (sumF delta) p (pairT p h) ≐ one := by
  refine Foundations.SingleIndexSums.single_sum delta p zero one (pairT p h)
    (le_trans Common.one_le_two hp) ?_
  ipra_enter [_hx]
  simp only [inst2, subst_eqb, Syn.subst_var, Matrix.cons_val_zero, PTm.subst_zero]
  exact (EulerProduct.eqb_comm' _ _).eqTrans (Common.mul_one_right _).eqSymm

/-- The signed complete correlation is `−1` for a shift prime to the modulus. -/
theorem correlation_unit_shift (p h : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) (unit : Γ ⊢[PRAAx] gcd h p ≐ one) :
    Γ ⊢[PRAAx] correlationPositive p h+one ≐ correlationNegative p h := by
  let data := pairT p h
  have pos := Common.pos_of_two_le hp.andE₁
  have atZero := character_zero p hp.andE₁
  have endReduction := character_remainder p p pos
  have atEndP : Γ ⊢[PRAAx] inst2 quadP p p ≐ zero := by
    ipra_rw [← endReduction.andE₁, dvd_self' pos, atZero.andE₁]
  have atEndM : Γ ⊢[PRAAx] inst2 quadM p p ≐ zero := by
    ipra_rw [← endReduction.andE₂, dvd_self' pos, atZero.andE₂]
  have positive : Γ ⊢[PRAAx] ap2 (sumF (addBody posBody delta)) p data ≐
      ap2 (sumF (Permutation.FS (shiftedCharacter quadP) inverseBody)) p data := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hx] with [hp, odd] using [data, Fermat.subst_prime]
    rw [inst2_addBody, Permutation.inst2_FS]
    ipra_rw [pos_body_at, delta_body_at, (correlation_row _ _ _ hp odd hx).andE₁,
      shifted_character_at, inverse_body_at]
  have negative : Γ ⊢[PRAAx] correlationNegative p h ≐
      ap2 (sumF (Permutation.FS (shiftedCharacter quadM) inverseBody)) p data := by
    unfold correlationNegative
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hx] with [hp, odd] using [data, Fermat.subst_prime]
    rw [Permutation.inst2_FS]
    ipra_rw [neg_body_at, (correlation_row _ _ _ hp odd hx).andE₂, shifted_character_at, inverse_body_at]
  have pTotal := (sum_add posBody delta p data).eqTrans
    (congrAdd (.eqRefl _) (delta_sum p h hp.andE₁))
  exact pTotal.eqSymm.eqTrans (by
    ipra_rw [positive, inverse_substitution quadP p h hp unit atZero.andE₁ atEndP,
      quad_orth hp odd, ← inverse_substitution quadM p h hp unit atZero.andE₂ atEndM, ← negative])

private theorem scaled_inverse_zero_shift (p h x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hx : Γ ⊢[PRAAx] lt x p) (diagonal : Γ ⊢[PRAAx] rem h p ≐ zero) :
    Γ ⊢[PRAAx] scaledInverse p h x ≐ zero := by
  ipra_rcases (eq_or_ne x zero) as zeroX | nonzero with [hp, hx, diagonal]
  · exact scaled_zero p h x zeroX
  · let Δ := neg (x ≐ zero) :: Γ
    have positive := LeanProofs.IPRA.OrderTactics.one_le_of_ne_zero nonzero
    have unit := unit_of_small p x hp hx positive
    have solution : Δ ⊢[PRAAx] rem (x*zero) p ≐ rem h p := by ipra_rw [mul_zero, rem_zero, diagonal]
    ipra_rw [scaled_positive p h x positive,
      ← res_unique hp.andE₁ unit (le_trans Common.one_le_two hp.andE₁) solution]

/-- A shift divisible by the prime gives a positive product at every nonzero residue. -/
theorem correlation_diagonal (p h : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) (diagonal : Γ ⊢[PRAAx] rem h p ≐ zero) :
    Γ ⊢[PRAAx] (correlationPositive p h+one ≐ p) ⋏ (correlationNegative p h ≐ zero) := by
  let data := pairT p h
  have rows : Γ ⊢[PRAAx] Fm.all
      (lt (var 0) (Syn.shift p) ⟶
        ((inst2 (addBody posBody delta) (var 0) (Syn.shift data) ≐ one) ⋏
          (inst2 negBody (var 0) (Syn.shift data) ≐ zero))) := by
    ipra_enter [hx] with [hp, odd, diagonal] using [data, Fermat.subst_prime]
    rw [inst2_addBody]
    let Q := Syn.shift p
    let H := Syn.shift h
    let x : PTm (n+1) := var 0
    have row := correlation_row Q H x hp odd hx
    have unitArg := congrSucc (scaled_inverse_zero_shift Q H x hp hx diagonal)
    have atOne := character_one Q hp
    ipra_split
    · ipra_rw [pos_body_at, delta_body_at, row.andE₁, unitArg, atOne.andE₁]
    · ipra_rw [neg_body_at, row.andE₂, unitArg, atOne.andE₂]
  have positive : Γ ⊢[PRAAx] ap2 (sumF (addBody posBody delta)) p data ≐
      ap2 (sumF (one : PTm 2)) p data := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hx]
    simpa only [Syn.shift, inst2, one, PTm.subst_succ, PTm.subst_zero]
      using (rows.allOpen.wk.impE hx).andE₁
  have negative : Γ ⊢[PRAAx] correlationNegative p h ≐ zero := by
    unfold correlationNegative
    refine sum_zero_of_bounded _ _ _ ?_
    ipra_enter [hx]
    simpa only [data, Syn.shift, subst_pairT] using (rows.allOpen.wk.impE hx).andE₂
  have pTotal := (sum_add posBody delta p data).eqTrans
    (congrAdd (.eqRefl _) (delta_sum p h hp.andE₁))
  exact .andI (pTotal.eqSymm.eqTrans (positive.eqTrans (sum_one_body p data))) negative

/-- The complete signed correlation is `p * [h ≡ 0 mod p] − 1`. -/
theorem complete_correlation (p h : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] correlationPositive p h+one ≐ correlationNegative p h+p*eqb (rem h p) zero := by
  ipra_rcases (eq_or_ne (rem h p) zero) as diagonal | nonzero with [hp, odd]
  · have total := correlation_diagonal p h hp odd diagonal
    ipra_rw! [total.andE₁, total.andE₂, eqb_of_eq diagonal]
  · have pos := Common.pos_of_two_le hp.andE₁
    have unit := (gcd_rem pos h).eqSymm.eqTrans (unit_of_small p (rem h p) hp
      (rem_lt' pos h) (LeanProofs.IPRA.OrderTactics.one_le_of_ne_zero nonzero))
    ipra_rw! [correlation_unit_shift p h hp odd unit, eqb_of_ne nonzero]

private theorem remainder_period (p x : PTm n) (pos : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] rem (p+x) p ≐ rem x p :=
  (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] p+x ≐ x+p*one) (.eqRefl p)).eqTrans
    (rem_add_mul' pos)

private theorem character_period (p x : PTm n) (pos : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] (inst2 quadP (p+x) p ≐ inst2 quadP x p) ⋏
      (inst2 quadM (p+x) p ≐ inst2 quadM x p) := by
  have before := character_remainder p (p+x) pos
  have after := character_remainder p x pos
  have period := remainder_period p x pos
  ipra_split
  · ipra_rw [← before.andE₁, period, after.andE₁]
  · ipra_rw [← before.andE₂, period, after.andE₂]

private theorem correlation_period (p h x : PTm n) (pos : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] (correlationPos p h (p+x) ≐ correlationPos p h x) ⋏
      (correlationNeg p h (p+x) ≐ correlationNeg p h x) := by
  have first := character_period p x pos
  have second := character_period p (x+h) pos
  have assoc : Γ ⊢[PRAAx] p+x+h ≐ p+(x+h) := add_assoc p x h
  unfold correlationPos correlationNeg productPositive productNegative
  ipra_split
  · ipra_rw [first.andE₁, first.andE₂, assoc, second.andE₁, second.andE₂]
  · ipra_rw [first.andE₁, first.andE₂, assoc, second.andE₁, second.andE₂]

private theorem sum_full_period (f : PTm 2) (p a data : PTm n)
    (periodic : Γ ⊢[PRAAx] Fm.all
      (inst2 f (Syn.shift p + var 0) (Syn.shift data) ≐ inst2 f (var 0) (Syn.shift data))) :
    Γ ⊢[PRAAx] ap2 (sumF (offB f)) p (pairT a data) ≐ ap2 (sumF f) p data := by
  have discardPeriod : Γ ⊢[PRAAx] ap2 (sumF (offB f)) a (pairT p data) ≐ ap2 (sumF f) a data := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [_hi]
    exact (inst2_offB_pair f (var 0) (Syn.shift p) (Syn.shift data)).eqTrans periodic.allOpen.wk
  have startAtOffset := sum_split (Γ := Γ) f a p data
  have startAtPeriod := (congrAp2 (Γ := Γ) (sumF f) (add_comm a p) (.eqRefl data)).eqTrans
    (sum_split f p a data)
  ipra_lc natEq startAtPeriod - natEq startAtOffset + natEq discardPeriod

/-- Sum of the positive parts over a period starting at a specified offset. -/
def offsetPositive (p h a : PTm n) : PTm n :=
  ap2 (sumF (offB posBody)) p (pairT a (pairT p h))

/-- Sum of the negative parts over a period starting at a specified offset. -/
def offsetNegative (p h a : PTm n) : PTm n :=
  ap2 (sumF (offB negBody)) p (pairT a (pairT p h))

/-- The complete correlation identity is unchanged by translating the summation interval. -/
theorem offset_correlation (p h a : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] offsetPositive p h a+one ≐ offsetNegative p h a+p*eqb (rem h p) zero := by
  let data := pairT p h
  have pos := Common.pos_of_two_le hp.andE₁
  have positive : Γ ⊢[PRAAx] offsetPositive p h a ≐ correlationPositive p h := by
    refine sum_full_period posBody p a data ?_
    ipra_enter with [pos] using [data]
    ipra_rw* [pos_body_at]
    exact (correlation_period _ _ _ pos).andE₁
  have negative : Γ ⊢[PRAAx] offsetNegative p h a ≐ correlationNegative p h := by
    refine sum_full_period negBody p a data ?_
    ipra_enter with [pos] using [data]
    ipra_rw* [neg_body_at]
    exact (correlation_period _ _ _ pos).andE₂
  ipra_rw [positive, negative, complete_correlation p h hp odd]

/-- Positive correlation summand at index `i` and parameter `⟨p,⟨a,b⟩⟩`. -/
abbrev pairPosBody : PTm 2 :=
  productPositive (fstT (var 1)) (fstT (sndT (var 1))+var 0) (sndT (sndT (var 1))+var 0)

/-- Negative correlation summand at index `i` and parameter `⟨p,⟨a,b⟩⟩`. -/
abbrev pairNegBody : PTm 2 :=
  productNegative (fstT (var 1)) (fstT (sndT (var 1))+var 0) (sndT (sndT (var 1))+var 0)

/-- The sum of the positive parts of the products at the two independently shifted residues. -/
def pairPositive (p a b : PTm n) : PTm n :=
  ap2 (sumF pairPosBody) p (pairT p (pairT a b))

/-- The sum of the negative parts of the products at the two independently shifted residues. -/
def pairNegative (p a b : PTm n) : PTm n :=
  ap2 (sumF pairNegBody) p (pairT p (pairT a b))

theorem pair_pos_body_at (p a b x : PTm n) :
    Γ ⊢[PRAAx] inst2 pairPosBody x (pairT p (pairT a b)) ≐
      productPositive p (a+x) (b+x) := by
  ipra_eval

theorem pair_neg_body_at (p a b x : PTm n) :
    Γ ⊢[PRAAx] inst2 pairNegBody x (pairT p (pairT a b)) ≐
      productNegative p (a+x) (b+x) := by
  ipra_eval

private theorem pair_product (p h a b x : PTm n) (pos : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (align : Γ ⊢[PRAAx] a+h ≐ p+b) :
    Γ ⊢[PRAAx] (correlationPos p h (a+x) ≐ productPositive p (a+x) (b+x)) ⋏
      (correlationNeg p h (a+x) ≐ productNegative p (a+x) (b+x)) := by
  have second : Γ ⊢[PRAAx] a+x+h ≐ p+(b+x) := by ipra_lc natEq align
  have period := character_period p (b+x) pos
  unfold correlationPos correlationNeg productPositive productNegative
  ipra_split
  · ipra_rw [second, period.andE₁, period.andE₂]
  · ipra_rw [second, period.andE₁, period.andE₂]

private theorem pair_indicator (p h a b : PTm n) (pos : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (ha : Γ ⊢[PRAAx] lt a p) (hb : Γ ⊢[PRAAx] lt b p) (align : Γ ⊢[PRAAx] a+h ≐ p+b) :
    Γ ⊢[PRAAx] eqb (rem h p) zero ≐ eqb a b := by
  have remA := (Division.div_mod_of_lt pos ha).andE₂
  have remB := (Division.div_mod_of_lt pos hb).andE₂
  have reread : Γ ⊢[PRAAx] rem (a+h) p ≐ b := by ipra_rw [align, remainder_period p b pos, remB]
  refine eqb_iff (.impI ?_) (.impI ?_)
  · have h0 : (rem h p ≐ zero) :: Γ ⊢[PRAAx] rem h p ≐ zero := Prf.hyp0
    have shift : (rem h p ≐ zero) :: Γ ⊢[PRAAx] rem h p ≐ rem zero p := by ipra_rw [h0, rem_zero p]
    have dropShift := (rem_add_congr pos.wk (.eqRefl (rem a p)) shift).eqTrans
      ((congrAp2 remF (add_zero a) (.eqRefl p)).eqTrans remA.wk)
    exact dropShift.eqSymm.eqTrans reread.wk
  · have congruent : (a ≐ b) :: Γ ⊢[PRAAx] h ≐ p := by
      ipra_lc natEq (align.wk (ψ := a ≐ b)) - natEq (Prf.hyp0 : (a ≐ b) :: Γ ⊢[PRAAx] a ≐ b)
    ipra_rw [congruent, dvd_self' pos.wk]

/-- The complete two-offset correlation is `p * [a = b] − 1` on the residue interval. -/
theorem pair_correlation (p a b : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) (ha : Γ ⊢[PRAAx] lt a p) (hb : Γ ⊢[PRAAx] lt b p) :
    Γ ⊢[PRAAx] pairPositive p a b+one ≐ pairNegative p a b+p*eqb a b := by
  let h := monus (p+b) a
  let data := pairT a (pairT p h)
  let pairData := pairT p (pairT a b)
  have pos := Common.pos_of_two_le hp.andE₁
  have align : Γ ⊢[PRAAx] a+h ≐ p+b :=
    (eq_add_of_le (le_trans (le_of_lt ha) (le_add_right p b))).eqSymm
  have positive : Γ ⊢[PRAAx] offsetPositive p h a ≐ pairPositive p a b := by
    refine sum_congr_bounded (offB posBody) pairPosBody data pairData p ?_
    ipra_enter [_hi] with [pos, align] using [data, pairData]
    ipra_rw [inst2_offB_pair, pos_body_at, (pair_product _ _ _ _ _ pos align).andE₁, pair_pos_body_at]
  have negative : Γ ⊢[PRAAx] offsetNegative p h a ≐ pairNegative p a b := by
    refine sum_congr_bounded (offB negBody) pairNegBody data pairData p ?_
    ipra_enter [_hi] with [pos, align] using [data, pairData]
    ipra_rw [inst2_offB_pair, neg_body_at, (pair_product _ _ _ _ _ pos align).andE₂, pair_neg_body_at]
  ipra_rw [← positive, ← negative, offset_correlation p h a hp odd, pair_indicator p h a b pos ha hb align]

#print axioms pair_correlation
#print axioms offset_correlation
#print axioms complete_correlation
#print axioms correlation_unit_shift
#print axioms scaled_inverse_twice
#print axioms correlation_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LegendreCorrelation
