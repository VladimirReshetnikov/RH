import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceSiteSum
import IPRADerivations.Algebra.FiniteSeries.GapProgressionSum

/-! # The positive exponents in the original prime gain

First extend both sums to a common endpoint and discard the tails
where p^e ≥ N. Then the initial zero is free in the unit stride and
the even terms are free away from the ramified prime. The character
condition enters only in the multiplicity at the surviving odd terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps fullGaps positive_entry_at
  sum_unit_gaps sum_full_gaps sum_odd_gaps)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binary_length_correct)
open LeanProofs.IPRA.Foundations.SequenceEvaluation (applyEntry)
open LeanProofs.IPRA.Foundations.BlockedSum (sum_trim)
open PrimeRemainderPlaceWeights (placeWeight place_weight_bounds)
open TerminalOriginalPrimeGain (selected gainRow zero_at_zero_exponent zero_at_far_power)
open TerminalLocalPrimeGain (multiplicity)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem ramified_multiplicity {p d : PTm k} (i : PTm k) (ram : Γ ⊢[PRAAx] p ≐ d) :
    Γ ⊢[PRAAx] multiplicity d p (succ i) ≐ one := by
  dsimp only [multiplicity]
  ipra_rw [Signum.sg_succ,eqb_of_eq ram,monus_self]
  ipra_ring

theorem even_multiplicity {p d : PTm k} (i : PTm k) (ne : Γ ⊢[PRAAx] neg (p ≐ d)) :
    Γ ⊢[PRAAx] multiplicity d p (two*i) ≐ zero := by
  dsimp only [multiplicity]
  ipra_rw [eqb_of_ne ne,par_double]
  ipra_ring

theorem inert_multiplicity {p d : PTm k} (i : PTm k) (ne : Γ ⊢[PRAAx] neg (p ≐ d))
    (inert : Γ ⊢[PRAAx] inst2 quadM p d ≐ one) :
    Γ ⊢[PRAAx] multiplicity d p (succ (two*i)) ≐ two := by
  have odd := (congrAp1 parF (succ_eq_add_one (Γ := Γ) (two*i))).eqTrans (par_double_succ i)
  dsimp only [multiplicity]
  ipra_rw [Signum.sg_succ,eqb_of_ne ne,monus_zero,inert,odd]
  ipra_ring

private theorem vanish (d p e q Q places x N b m τ : PTm k)
    (long : Γ ⊢[PRAAx] gainRow d p e Q places x N b (x*b) τ ≐ zero)
    (short : Γ ⊢[PRAAx] gainRow d p e Q places x N b
      (placeWeight (selected places τ) x N b) τ ≐ zero) :
    Γ ⊢[PRAAx] siteGain d p e q Q places x N b m τ ≐ zero := by
  dsimp only [siteGain]
  ipra_rw [long,short,mul_zero,mul_zero,zero_add]

theorem site_zero (d p q Q places x N b m τ : PTm k) :
    Γ ⊢[PRAAx] siteGain d p zero q Q places x N b m τ ≐ zero := by
  apply vanish <;> exact zero_at_zero_exponent _ _ _ _ _ _ _ _ _ _ (.eqRefl _)

theorem site_even (d p i q Q places x N b m τ : PTm k) (ne : Γ ⊢[PRAAx] neg (p ≐ d)) :
    Γ ⊢[PRAAx] siteGain d p (two*i) q Q places x N b m τ ≐ zero := by
  apply vanish <;> exact mul_eq_zero_of_left (even_multiplicity i ne)

theorem site_far (d p e q Q places x N b m τ : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (far : Γ ⊢[PRAAx] le N (pw p e)) :
    Γ ⊢[PRAAx] siteGain d p e q Q places x N b m τ ≐ zero := by
  have small := (place_weight_bounds (selected places τ) Q x N b hQ hx hN hb div).andE₂.andE₂.andE₁
  have cover := le_trans small (le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b hx))
  apply vanish
  · exact zero_at_far_power _ _ _ _ _ _ _ _ _ _ hQ hp hx hN hb div (le_refl _) far
  exact zero_at_far_power _ _ _ _ _ _ _ _ _ _ hQ hp hx hN hb div cover far

private theorem trim_site (d p q Q places x N b m τ L T : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (far : Γ ⊢[PRAAx] le N (pw p L)) (len : Γ ⊢[PRAAx] le L T) :
    let y := pairT (gainInputs d p q Q places x N b m) τ
    Γ ⊢[PRAAx] ap2 (sumF gainCell) T y ≐ ap2 (sumF gainCell) L y := by
  dsimp only
  refine sum_trim _ _ _ _ len ?_
  ipra_enter [_hi,large] with [hp,hQ,hx,hN,hb,div,far] using [subst_gainInputs,pw,subst_ap2,dvd,rem]
  exact (gain_cell_at _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (site_far _ _ _ _ _ _ _ _ _ _ _ hp hQ hx hN hb div (le_trans far (pw_le_pw_exp hp large)))

/-- Either bound can be the larger one. -/
theorem sum_at_length (d p q Q places x N b m τ L : PTm k)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (far : Γ ⊢[PRAAx] le N (pw p L)) :
    let z := gainInputs d p q Q places x N b m
    Γ ⊢[PRAAx] sumAt N z τ ≐ ap2 (sumF gainCell) L (pairT z τ) := by
  have pos := le_trans Common.one_le_two hp
  have cover := le_trans (binary_length_correct N).andE₁ (pw_le_pw _ hp)
  have trim := trim_site (Γ := Γ) d p q Q places x N b m τ
  exact (trim _ _ pos hQ hx hN hb div cover (le_add_right _ L)).eqSymm.eqTrans
    (trim _ _ pos hQ hx hN hb div far (le_add_left _ _))

def gapGain (E r z τ : PTm k) :=
  ap2 (sumF (applyEntry gainCell)) r (pairT E (pairT z τ))

ipra_subst gapGain

theorem positive_gain_at (d p q Q places x N b m τ u r i : PTm k) (hi : Γ ⊢[PRAAx] lt i r) :
    let z := gainInputs d p q Q places x N b m
    Γ ⊢[PRAAx] inst2 (applyEntry gainCell) i (pairT (positiveGaps u r) (pairT z τ)) ≐
      siteGain d p (succ (u*i)) q Q places x N b m τ :=
  (positive_entry_at gainCell _ _ _ _ hi).eqTrans (gain_cell_at _ _ _ _ _ _ _ _ _ _ _)

theorem sum_at_full (d p q Q places x N b m τ r : PTm k)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (far : Γ ⊢[PRAAx] le N (pw p r)) :
    let z := gainInputs d p q Q places x N b m
    Γ ⊢[PRAAx] sumAt N z τ ≐ gapGain (fullGaps r) (succ r) z τ := by
  have last := le_trans far (pw_le_pw_exp (le_trans Common.one_le_two hp) (le_succ_self r))
  exact (sum_at_length d p q Q places x N b m τ _ hp hQ hx hN hb div last).eqTrans
    (sum_full_gaps gainCell r _)

theorem sum_at_unit (d p q Q places x N b m τ r : PTm k)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (far : Γ ⊢[PRAAx] le N (pw p r)) :
    let z := gainInputs d p q Q places x N b m
    Γ ⊢[PRAAx] sumAt N z τ ≐ gapGain (positiveGaps one r) r z τ := by
  have last := le_trans far (pw_le_pw_exp (le_trans Common.one_le_two hp) (le_succ_self r))
  have off := (gain_cell_at (Γ := Γ) d p zero q Q places x N b m τ).eqTrans (site_zero _ _ _ _ _ _ _ _ _ _)
  refine (sum_at_length d p q Q places x N b m τ _ hp hQ hx hN hb div last).eqTrans ?_
  exact (sum_unit_gaps gainCell r _).eqTrans ((congrAdd off (.eqRefl _)).eqTrans (zero_add _))

theorem sum_at_odd (d p q Q places x N b m τ r : PTm k)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (far : Γ ⊢[PRAAx] le N (pw p r)) (ne : Γ ⊢[PRAAx] neg (p ≐ d)) :
    let z := gainInputs d p q Q places x N b m
    Γ ⊢[PRAAx] sumAt N z τ ≐ gapGain (positiveGaps two r) r z τ := by
  have wide : Γ ⊢[PRAAx] le r (two*r) := by ipra_le!
  have last := le_trans far (pw_le_pw_exp (le_trans Common.one_le_two hp) wide)
  refine (sum_at_length d p q Q places x N b m τ _ hp hQ hx hN hb div last).eqTrans ?_
  apply sum_odd_gaps
  ipra_enter [_hi] with [ne] using [subst_gainInputs]
  exact (gain_cell_at _ _ _ _ _ _ _ _ _ _ _).eqTrans (site_even _ _ _ _ _ _ _ _ _ _ _ ne)

#print axioms ramified_multiplicity
#print axioms even_multiplicity
#print axioms inert_multiplicity
#print axioms site_zero
#print axioms site_even
#print axioms site_far
#print axioms sum_at_length
#print axioms positive_gain_at
#print axioms sum_at_full
#print axioms sum_at_unit
#print axioms sum_at_odd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
