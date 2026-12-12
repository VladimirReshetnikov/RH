import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeExponentSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainLogBudget
import IPRADerivations.Core.SpecializeTactic

/-! Restrict the rounding charge to the support of the original
exponents while retaining the same determinant weight. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeWeightSupport

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainFold (weighted)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open PrimeRemainderHarmonicBound (logNum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def mask (X P i : PTm n) := sg (monus X i+eqb i P)

ipra_subst mask [sg,subst_eqb]
ipra_subst logNum [LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.S,subst_ap2]

/-- Only active primes charge a unit of rounding error. -/
def column (s : SourceData) (w : PTm 2) : PTm 2 :=
  mask (scalarAt s.far (var 1)) (scalarAt s.exceptionPrime (var 1)) (var 0)*w

private theorem column_at (s : SourceData) (w : PTm 2) (i y : PTm n) :
    inst2 (column s w) i y =
      mask (scalarAt s.far y) (scalarAt s.exceptionPrime y) i*inst2 w i y := by
  unfold column
  rw [inst2_mul]
  simp only [inst2,subst_mask,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem mask_zero (X P i : PTm n) (large : Γ ⊢[PRAAx] le X i)
    (other : Γ ⊢[PRAAx] neg (i ≐ P)) : Γ ⊢[PRAAx] mask X P i ≐ zero := by
  unfold mask
  exact (Common.congrSg ((congrAdd large (eqb_of_ne other)).eqTrans (add_zero _))).eqTrans sg_zero

private theorem column_le (s : SourceData) (w : PTm 2) (i y : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (column s w) i y) (inst2 w i y) := by
  rw [column_at]
  exact le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ (Common.sg_le_one _))

private theorem weight_eq_of_mask (s : SourceData) (w f : PTm 2) (i y : PTm n)
    (h : Γ ⊢[PRAAx] mask (scalarAt s.far y) (scalarAt s.exceptionPrime y) i ≐ one) :
    Γ ⊢[PRAAx] inst2 (f*column s w) i y ≐ inst2 (f*w) i y := by
  rw [inst2_mul,inst2_mul,column_at]
  exact congrMul (.eqRefl _) ((congrMul h (.eqRefl _)).eqTrans (one_mul _))

private theorem rows (s : SourceData) (w : PTm 2) (i y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y)) :
    Γ ⊢[PRAAx] inst2 (s.rounded.pos*column s w) i y ≐ inst2 (s.rounded.pos*w) i y ⋏
      inst2 (s.rounded.neg*column s w) i y ≐ inst2 (s.rounded.neg*w) i y := by
  let X := scalarAt s.far y
  let P := scalarAt s.exceptionPrime y
  refine .orE (lt_or_le i X) ?_ ?_
  · ipra_branch small
    have positive := le_trans (Common.one_le_monus_of_lt i X small) (le_add_right _ (eqb i P))
    have h : (lt i X)::Γ ⊢[PRAAx] mask X P i ≐ one := Common.sg_of_one_le positive
    exact .andI (weight_eq_of_mask s w _ i y h) (weight_eq_of_mask s w _ i y h)
  · ipra_branch large with [hQ,hx,hN,hb,div]
    refine .orE (eq_or_ne i P) ?_ ?_
    · ipra_branch level
      have positive : (i ≐ P)::le X i::Γ ⊢[PRAAx] le one (monus X i+eqb i P) :=
        le_congr (.eqRefl _) (congrAdd (.eqRefl _) (eqb_of_eq level)).eqSymm
          (le_add_left one (monus X i))
      have h : (i ≐ P)::le X i::Γ ⊢[PRAAx] mask X P i ≐ one := Common.sg_of_one_le positive
      exact .andI (weight_eq_of_mask s w _ i y h) (weight_eq_of_mask s w _ i y h)
    · ipra_branch other with [hQ,hx,hN,hb,div,large]
      have zeroAt := TerminalPrimeExponentSupport.zero_after_far s i y hQ hx hN hb div large other
      rw [inst2_mul,inst2_mul,inst2_mul,inst2_mul]
      exact .andI ((mul_eq_zero_of_left zeroAt.andE₁).eqTrans (mul_eq_zero_of_left zeroAt.andE₁).eqSymm)
        ((mul_eq_zero_of_left zeroAt.andE₂).eqTrans (mul_eq_zero_of_left zeroAt.andE₂).eqSymm)

/-- The restricted weights are pointwise smaller. Their use leaves
the signed prime sum of the original rounded rows equal. -/
theorem supported (s : SourceData) (w : PTm 2) (N y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 (column s w) (var 0) (Syn.shift y)) (inst2 w (var 0) (Syn.shift y))) ⋏
      ZT.eq ((weighted s.rounded (column s w)).sum N y) ((weighted s.rounded w).sum N y) := by
  refine .andI ?_ ?_
  · ipra_enter [_inside]
    exact column_le s w _ _
  · have both : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
        inst2 (s.rounded.pos*column s w) (var 0) (Syn.shift y) ≐ inst2 (s.rounded.pos*w) (var 0) (Syn.shift y) ⋏
        inst2 (s.rounded.neg*column s w) (var 0) (Syn.shift y) ≐ inst2 (s.rounded.neg*w) (var 0) (Syn.shift y)) := by
      ipra_enter [_inside] with [hQ,hx,hN,hb,div] using [subst_scalarAt]
      exact rows s w (var 0) (Syn.shift y) hQ hx hN hb div
    have pos : Γ ⊢[PRAAx] ap2 (sumF (s.rounded.pos*column s w)) N y ≐ ap2 (sumF (s.rounded.pos*w)) N y := by
      ipra_sum_congr [inside]
      exact (both.allOpen.wk.impE inside).andE₁
    have neg : Γ ⊢[PRAAx] ap2 (sumF (s.rounded.neg*column s w)) N y ≐ ap2 (sumF (s.rounded.neg*w)) N y := by
      ipra_sum_congr [inside]
      exact (both.allOpen.wk.impE inside).andE₂
    exact congrAdd pos neg.eqSymm

/-- The unrounded positive sum uses only primes below the far
cutoff. Within that prefix the supported weight is the full weight. -/
theorem positive_prefix (s : SourceData) (w : PTm 2) (N y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y))
    (inside : Γ ⊢[PRAAx] le (scalarAt s.far y) N) :
    Γ ⊢[PRAAx] ap2 (sumF (s.signed.pos*column s w)) N y ≐
      ap2 (sumF (s.signed.pos*w)) (scalarAt s.far y) y := by
  let X := scalarAt s.far y
  have cut : Γ ⊢[PRAAx] ap2 (sumF (s.signed.pos*column s w)) N y ≐
      ap2 (sumF (s.signed.pos*column s w)) X y := by
    ipra_sum_cut from inside [small] with [hQ,hx,hN,hb,div] using [X,subst_scalarAt]
    rw [inst2_mul]
    let y' := Syn.shift y
    exact mul_eq_zero_of_left (TerminalPrimeExponentSupport.positive_zero_after_far s _ y'
      hQ hx hN hb div (le_add_right _ _))
  refine cut.eqTrans ?_
  ipra_sum_congr [small] using [X,subst_scalarAt]
  have positive := le_trans (Common.one_le_monus_of_lt _ _ small)
    (le_add_right _ (eqb (var 0) (scalarAt s.exceptionPrime (Syn.shift y))))
  exact weight_eq_of_mask s w s.signed.pos (var 0) (Syn.shift y) (Common.sg_of_one_le positive)

/-- The literal support pays one logarithm per row below the far
cutoff, plus the logarithm of the level prime. -/
theorem log_budget (s : SourceData) (w : PTm 2) (y M F : PTm n)
    (farBelow : Γ ⊢[PRAAx] le (scalarAt s.far y) (scalarAt s.exceptionPrime y))
    (logBound : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ (scalarAt s.exceptionPrime y))) ⟶
      le (inst2 w (var 0) (Syn.shift y)) (logNum (Syn.shift M) (Syn.shift F) (var 0)))) :
    let X := scalarAt s.far y
    let P := scalarAt s.exceptionPrime y
    Γ ⊢[PRAAx] le (ap2 (sumF (column s w)) (succ P) y) (X*(X*F)+logNum M F P) := by
  intro X P
  refine TerminalGainLogBudget.log_budget (column s w) X P y M F _ farBelow ?_ ?_ ?_ (le_refl _)
  · ipra_enter [inside] with [farBelow]
    have within := le_trans inside (le_trans farBelow (le_succ_self (Syn.shift P)))
    exact le_trans (column_le s w _ _) (logBound.allOpen.wk.impE within)
  · ipra_enter [inside] with [farBelow]
    let i := Syn.shift X+var 0
    have smaller := le_congr (add_succ (Syn.shift X) (var 0)) (eq_add_of_le farBelow).eqSymm
      (add_le_add_left (Syn.shift X) (by simpa only [lt,Syn.shift,PTm.subst_monus] using inside))
    rw [column_at]
    have zeroAt := mask_zero (Syn.shift X) (Syn.shift P) i (le_add_right _ _) (Common.ne_of_lt smaller)
    exact mul_eq_zero_of_left (by simpa only [i,X,P,Syn.shift,subst_scalarAt] using zeroAt)
  · have self : Γ ⊢[PRAAx] lt P (succ P) := le_refl _
    ipra_specialize logBound at P as bound with [self] using [subst_logNum]
    exact le_trans (column_le s w P y) bound

#print axioms positive_prefix
#print axioms supported
#print axioms log_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeWeightSupport
