import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMultiplierPrice
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeFactorDigits

/-! # Pricing the mesh of a rational multiplier

For a positive integer D, the total multiplicity of its prime factors
up to any cutoff is bounded by the binary logarithm of D. Apply this
to both terms in a rational representation. -/

set_option autoImplicit false
set_option maxHeartbeats 880000

namespace LeanProofs.IPRA.AnalyticNumberTheory

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open ChebyshevPi (exp_le_of_pw_le)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalGainCopies (copies constant_at)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalGainWeight (mask size)
open RationalLogarithmRate (under)
open RationalPrimeValuation (nonzero value subst_value)
open RationalSupMetric (numeratorOf denominatorOf)
open Valuation (val isP isP_01 prime_of_isP)

namespace FactorVector

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplicityBody : PTm 2 := isP (var 0)*val (var 0) (var 1)
def multiplicity (N D : PTm n) := ap2 (sumF multiplicityBody) N D

ipra_subst multiplicity

theorem multiplicity_succ (i D : PTm n) :
    Γ ⊢[PRAAx] multiplicity (succ i) D ≐ multiplicity i D+isP i*val i D := by
  have h := sum_succ (Γ := Γ) multiplicityBody i D
  unfold multiplicityBody at h
  rw [PTm.subst_mul,subst_isP,subst_val] at h
  exact h

theorem multiplicity_power (N D : PTm n) : Γ ⊢[PRAAx] le (pw two (multiplicity N D)) (R N D) := by
  ipra_induct N (le_QF _ _) using [subst_multiplicity,subst_R,pw]
  · have a := (congrAp2 (Γ := Γ) powF (sum_zero multiplicityBody D) (.eqRefl two)).eqTrans
      (pw_zero two)
    exact le_congr a.eqSymm (prod_zero fB D).eqSymm (le_refl one)
  ipra_step [ih] using [subst_multiplicity,subst_R,pw]
  ipra_scope i sh Δ shifting [D]
  have b : Δ ⊢[PRAAx] le (pw two (isP i*val i D')) (pw i (isP i*val i D')) := by
    ipra_cases isP_01 i as [off,on]
    · ipra_rw [mul_eq_zero_of_left (b := val i D') off,pw_zero,pw_zero] using [pw]
      exact le_refl _
    exact pw_le_pw _ (prime_of_isP on).andE₁
  exact le_congr ((pw_add _ _ _).eqSymm.eqTrans
    (congrAp2 powF (multiplicity_succ i D').eqSymm (.eqRefl two)))
    (R_succ i D').eqSymm (Common.mul_le_mul ih b)

theorem multiplicity_le (N : PTm n) {D : PTm n} (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (pw two (multiplicity N D)) D :=
  le_trans (multiplicity_power N D)
    (dvd_le' (R_pos N D) (inv_all (Common.pos_of_one_le hd)).andE₁ (Common.pos_of_one_le hd))

end FactorVector

namespace SignedPrimeHeight

open FactorVector (multiplicity multiplicityBody multiplicity_le subst_isP subst_val)

variable {Γ : List (Fm PTm 1)} {s : Scale} {q M X : PTm 1} {ζ : ZT 1}

theorem multiplier_size (q c N : PTm 1) :
    Γ ⊢[PRAAx] size (copies (multiplierRow q) c) N (var 0) ≐ c*
      (multiplicity N (denominatorOf q)+multiplicity N (zabs (numeratorOf q))) := by
  unfold size copies weighted ZB.sum FactorVector.multiplicity
  ipra_sum_lin on N [_hi]
  simp only [multiplicityBody,inst2,mask,multiplierRow,value]
  repeat' first | rw [subst_isP] | rw [subst_val] | rw [PTm.subst_mul]
  simp only [Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,subst_scalarAt,
    RationalSupMetric.subst_denominatorOf,RationalSupMetric.subst_numeratorOf,
    Foundations.GapDecision.subst_zabs]
  simp only [GRH.TerminalGainPrice.at_shift,Syn.shift]
  ipra_ring

theorem multiplier_mesh (c N : PTm 1) (hq : Γ ⊢[PRAAx] nonzero q)
    (sizeBound : Γ ⊢[PRAAx] le (zabs (numeratorOf q)*denominatorOf q) (pw two M)) :
    Γ ⊢[PRAAx] le (size (copies (multiplierRow q) c) N (var 0)) (c*M) := by
  have h := Common.mul_le_mul (multiplicity_le N hq)
    (multiplicity_le N (RationalNormalForm.denominator_positive q))
  have low := le_congr (pw_add two _ _).eqSymm (.eqRefl _) h
  have count := exp_le_of_pw_le (le_trans low sizeBound)
  exact le_congr (multiplier_size q c N).eqSymm (.eqRefl _)
    (mul_le_mul_left _ (le_congr (add_comm _ _) (.eqRefl _) count))

theorem multiplierPrice_of_size
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) (s.U*s.F) ζ)
    (cover : Γ ⊢[PRAAx] lt (denominatorOf q) s.N)
    (mesh : Γ ⊢[PRAAx] le (zabs (numeratorOf q)*denominatorOf q) (pw two M))
    (pay : Γ ⊢[PRAAx] zle (ζ+ZT.ofNat (s.U*s.F)) (ZT.ofNat X)) :
    Γ ⊢[PRAAx] multiplierPrice s q M X ζ :=
  .andI arch (.andI cover (.andI (multiplier_mesh _ _ arch.andE₁.andE₁ mesh) pay))

#print axioms multiplier_mesh
#print axioms multiplierPrice_of_size

end SignedPrimeHeight
end LeanProofs.IPRA.AnalyticNumberTheory
