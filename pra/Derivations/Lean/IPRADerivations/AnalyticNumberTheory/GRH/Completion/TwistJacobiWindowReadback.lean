import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistPeriodicWindowEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiMeanZero
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiPrimeEnergy
import IPRADerivations.Foundations.BoundedSyntax

/-!
# Reading Jacobi window energy from the weighted transform

The input is one on columns below the window length and zero on the
other columns. Its energy is the window length. Every weighted output
row therefore reads the signed periodic window at that starting point.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistJacobiWindowReadback

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_one_iff lt_bit_cases)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.Probability.Variance (ad)
open JacobiGramColumn (kernel character kernel_parts_at)
open FiniteGramEnergy (energy entry)
open JacobiMeanZero (positiveBody negativeBody positive_at negative_at)
open TwistDyadicIntervalBound (rowEnergy energyBudget energyFrom)
open DyadicCharacterIntervals (shiftedWindow shifted_window_at)
open AbsDiff (absd absd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The length lives in the signed input's parameter slot. -/
abbrev prefixWeights : ZB := ZB.ofNat (ltBit (var 0) (var 1))

private theorem weight_of_lt {j L : PTm n} (h : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] ltBit j L ≐ one := (lt_bit_one_iff j L).iffMpr h

private theorem weight_of_le {L j : PTm n} (h : Γ ⊢[PRAAx] le L j) :
    Γ ⊢[PRAAx] ltBit j L ≐ zero := by
  refine .orE (lt_bit_cases j L) Prf.hyp0 ?_
  ipra_branch bad with [h]
  exact le_lt_absurd _ h ((lt_bit_one_iff j L).iffMp bad)

private theorem weight_read (j L : PTm n) :
    prefixWeights.val j L = ZT.ofNat (ltBit j L) := by
  simp only [prefixWeights, ZB.ofNat, ZB.val, ZT.ofNat, inst2,
    LeanProofs.IPRA.Foundations.BoundedSyntax.subst_ltBit, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, PTm.subst_zero]

private theorem sum_cut {f g : PTm 2} (m L x y : PTm n) (hm : Γ ⊢[PRAAx] le L m)
    (head : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))))
    (tail : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (monus m L)) ⟶
      (inst2 (offB f) (var 0) (Syn.shift (pairT L x)) ≐ zero))) :
    Γ ⊢[PRAAx] ap2 (sumF f) m x ≐ ap2 (sumF g) L y := by
  have split := (congrAp2 (sumF f) (eq_add_of_le hm) (.eqRefl x)).eqTrans (sum_split f L (monus m L) x)
  have first := sum_congr_bounded f g x y L head
  have last := cps_sum_const (offB f)
    (N := monus m L) (x := pairT L x) (L := zero)
    (by simpa only [Syn.shift, PTm.subst_zero] using tail)
  exact split.eqTrans ((congrAdd first (last.eqTrans (mul_zero _))).eqTrans (add_zero _))

private abbrev indicatorSquare : PTm 2 :=
  zabs (ZT.ofNat (ltBit (var 0) (var 1))) * zabs (ZT.ofNat (ltBit (var 0) (var 1)))

private theorem indicator_square_at (j L : PTm n) :
    Γ ⊢[PRAAx] inst2 indicatorSquare j L ≐ ltBit j L*ltBit j L := by
  have magnitude := LeanProofs.IPRA.Foundations.GapDecision.zabs_ofNat (Γ := Γ) (ltBit j L)
  simp only [indicatorSquare, inst2, zabs, ad, ZT.ofNat, PTm.subst_mul, PTm.subst_add,
    PTm.subst_monus, LeanProofs.IPRA.Foundations.BoundedSyntax.subst_ltBit, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, PTm.subst_zero]
  exact congrMul magnitude magnitude

/-- The squared norm of the padded input is its window length. -/
theorem prefix_weights_energy (m L : PTm n) (hm : Γ ⊢[PRAAx] le L m) :
    Γ ⊢[PRAAx] JacobiPrimeEnergy.inputEnergy prefixWeights m L ≐ L := by
  refine (sum_cut (f := indicatorSquare) (g := (one : PTm 2)) m L L L hm ?_ ?_).eqTrans (sum_one_body L L)
  · ipra_enter [hi]
    let Δ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift
    have atJ := indicator_square_at (Γ := Δ) (var 0) (Syn.shift L)
    have bit := weight_of_lt hi
    simpa only [Δ, Syn.shift, inst2, PTm.subst_succ, PTm.subst_zero, one] using
      (atJ.eqTrans ((congrMul bit bit).eqTrans (one_mul one)))
  · ipra_enter [_hi] using [subst_pairT]
    let L' := Syn.shift L
    let j : PTm (n+1) := var 0
    have bit := weight_of_le (Γ := lt j (monus (Syn.shift m) L') :: Γ.map Fm.shift) (le_add_right L' j)
    exact (inst2_offB_pair indicatorSquare j L' L').eqTrans
      ((indicator_square_at (L'+j) L').eqTrans ((congrMul bit bit).eqTrans (mul_zero zero)))

private abbrev kernelMask := kernel prefixWeights

private theorem masked_entry (m u j L : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    let entry := FiniteGramEnergy.entry kernelMask u j (pairT m L)
    let P := inst2 (offB (perB positiveBody)) j (pairT u (pairT m m))
    let M := inst2 (offB (perB negativeBody)) j (pairT u (pairT m m))
    Γ ⊢[PRAAx] (entry.pos ≐ P*ltBit j L) ⋏ (entry.neg ≐ M*ltBit j L) := by
  intro entry P M
  have parts := kernel_parts_at (Γ := Γ) prefixWeights m u j L
  rw [weight_read] at parts
  have rel := JacobiCharacter.remainder_parts m (u+j) hm
  have readP := (offPer_at positiveBody j u m m).eqTrans (by simpa only [positive_at] using rel.andE₁)
  have readM := (offPer_at negativeBody j u m m).eqTrans (by simpa only [negative_at] using rel.andE₂)
  have productP : Γ ⊢[PRAAx] (character m (u+j) * ZT.ofNat (ltBit j L)).pos ≐ P*ltBit j L := by
    change Γ ⊢[PRAAx] JacobiCharacter.positive m (u+j)*ltBit j L+JacobiCharacter.negative m (u+j)*zero ≐ _
    ipra_lc 𝔞 (ltBit j L) * natEq readP.eqSymm
  have productM : Γ ⊢[PRAAx] (character m (u+j) * ZT.ofNat (ltBit j L)).neg ≐ M*ltBit j L := by
    change Γ ⊢[PRAAx] JacobiCharacter.positive m (u+j)*zero+JacobiCharacter.negative m (u+j)*ltBit j L ≐ _
    ipra_lc 𝔞 (ltBit j L) * natEq readM.eqSymm
  exact .andI (parts.andE₁.eqTrans productP) (parts.andE₂.eqTrans productM)

private theorem row_of_mask (K : PTm 3) (g : PTm 2) (m u L : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (length : Γ ⊢[PRAAx] le L m)
    (read : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (p a j B : PTm k),
      (Δ ⊢[PRAAx] p ≐ succ (pred p)) →
      (Δ ⊢[PRAAx] inst3 K a j (pairT p B) ≐
        inst2 (offB (perB g)) j (pairT a (pairT p p))*ltBit j B)) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB K)) m (pairT u (pairT m L)) ≐
      DyadicCharacterIntervals.window (perB g) u L (pairT m m) := by
  have row_at {k : ℕ} {Δ : List (Fm PTm k)} (p a j B : PTm k) (hp : Δ ⊢[PRAAx] p ≐ succ (pred p)) :
      Δ ⊢[PRAAx] inst2 (rowB K) j (pairT a (pairT p B)) ≐
        inst2 (offB (perB g)) j (pairT a (pairT p p))*ltBit j B := by
    rw [inst2_rowB]
    exact (congrInst3 K (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans (read p a j B hp)
  refine sum_cut m L _ _ length ?_ ?_
  · ipra_enter [hi] with [hm] using [subst_pairT]
    have step := row_at (Syn.shift m) (Syn.shift u) (var 0) (Syn.shift L) hm
    exact step.eqTrans ((congrMul (.eqRefl _) (weight_of_lt hi)).eqTrans (Common.mul_one_right _))
  · ipra_enter [_hi] with [hm] using [subst_pairT]
    let P := Syn.shift m
    let U := Syn.shift u
    let B := Syn.shift L
    let j : PTm (n+1) := var 0
    have step := row_at P U (B+j) B hm
    exact (inst2_offB_pair (rowB K) j B (pairT U (pairT P B))).eqTrans
      (step.eqTrans (mul_eq_zero_of_right (weight_of_le (le_add_right B j))))

private theorem masked_row (m u L : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (length : Γ ⊢[PRAAx] le L m) :
    let value := kernelMask.rows.val u (pairT m (pairT m L))
    Γ ⊢[PRAAx] (value.pos ≐ DyadicCharacterIntervals.window (perB positiveBody) u L (pairT m m)) ⋏
      (value.neg ≐ DyadicCharacterIntervals.window (perB negativeBody) u L (pairT m m)) := by
  intro value
  have p := row_of_mask kernelMask.pos positiveBody m u L hm length
    (fun p a j B hp => (masked_entry p a j B hp).andE₁)
  have q := row_of_mask kernelMask.neg negativeBody m u L hm length
    (fun p a j B hp => (masked_entry p a j B hp).andE₂)
  exact .andI ((oB_at kernelMask.pos u m (pairT m L)).eqTrans p)
    ((oB_at kernelMask.neg u m (pairT m L)).eqTrans q)

private theorem masked_energy_zero (m L : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (length : Γ ⊢[PRAAx] le L m) :
    Γ ⊢[PRAAx] energy kernelMask m m (pairT m L) ≐
      rowEnergy (perB positiveBody) (perB negativeBody) zero L m (pairT m m) := by
  let K := absd (oB kernelMask.pos) (oB kernelMask.neg)
  let C := absd (shiftedWindow (perB positiveBody)) (shiftedWindow (perB negativeBody))
  change Γ ⊢[PRAAx] ap2 (sumF (K*K)) m (pairT m (pairT m L)) ≐
    ap2 (sumF (C*C)) m (pairT L (pairT zero (pairT m m)))
  refine sum_congr_bounded _ _ _ _ m ?_
  ipra_enter [_hi] with [hm, length] using [subst_pairT]
  let M := Syn.shift m
  let L' := Syn.shift L
  let u : PTm (n+1) := var 0
  let Δ := lt u M :: Γ.map Fm.shift
  have left := masked_row M u L' hm length
  have rightP := shifted_window_at (Γ := Δ) (perB positiveBody) u zero L' (pairT M M)
  have rightM := shifted_window_at (Γ := Δ) (perB negativeBody) u zero L' (pairT M M)
  ipra_rw [zero_add u] at rightP
  ipra_rw [zero_add u] at rightM
  have a := absd_congr (left.andE₁.eqTrans rightP.eqSymm) (left.andE₂.eqTrans rightM.eqSymm)
  simp only [K, C, inst2, absd, PTm.subst_mul, PTm.subst_add, PTm.subst_monus]
  exact congrMul a a

/-- The indicator-input transform gives the complete energy of the periodic Jacobi windows. -/
theorem energy_read (s L m : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (length : Γ ⊢[PRAAx] le L m) :
    Γ ⊢[PRAAx] rowEnergy (perB positiveBody) (perB negativeBody) s L m (pairT m m) ≐
      energy kernelMask m m (pairT m L) :=
  (TwistPeriodicWindowEnergy.energy_start_eq positiveBody negativeBody s L m m hm).eqTrans
    (masked_energy_zero m L hm length).eqSymm

/-- The complete weighted contraction supplies the literal window bound. -/
theorem window_le (s L m : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (length : Γ ⊢[PRAAx] le L m)
    (bound : Γ ⊢[PRAAx] le (energy kernelMask m m (pairT m L))
      (m*JacobiPrimeEnergy.inputEnergy prefixWeights m L)) :
    Γ ⊢[PRAAx] le (rowEnergy (perB positiveBody) (perB negativeBody) s L m (pairT m m)) (m*L) :=
  le_congr (energy_read s L m hm length).eqSymm (congrMul (.eqRefl m) (prefix_weights_energy m L length)) bound

/-- At an odd prime the uniform window-energy certificate follows unconditionally. -/
theorem prime_budget (p : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] energyBudget (perB positiveBody) (perB negativeBody) p (pairT p p) := by
  unfold energyBudget energyFrom
  ipra_enter [length] with [hp, odd] using [TwistDyadicIntervalBound.subst_rowEnergy, subst_pairT]
  let P := Syn.shift (Syn.shift p)
  let L : PTm (n+2) := var 0
  have pos := Common.pos_of_two_le hp.andE₁
  exact window_le (var 1) L P pos length
    (JacobiPrimeEnergy.energy_le prefixWeights P P L hp odd pos (le_refl P))

#print axioms prefix_weights_energy
#print axioms energy_read
#print axioms window_le
#print axioms prime_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistJacobiWindowReadback
