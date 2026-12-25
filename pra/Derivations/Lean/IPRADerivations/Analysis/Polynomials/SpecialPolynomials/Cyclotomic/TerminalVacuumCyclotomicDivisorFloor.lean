import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicDivisorReadback
import IPRADerivations.Analysis.Trigonometry.SineProducts.Bounds.GaussianSineProductHeadLower
import IPRADerivations.Core.InductTactics

/-! A lower bound for each positive proper factor pays the complete
stored divisor product. The proof follows the ordered accumulator and
charges one denominator factor even at a skipped index. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicDivisorFloor

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicCompositeDivides (lead_congr)
open CyclotomicCompositeStage (stage)
open CyclotomicCompositeValues (phi_lead)
open CyclotomicExactDivides (cyclotomicExact subst_cyclotomicExact exact_at_of)
open CyclotomicProgramTable (cyclotomicList subst_cyclotomicList)
open GaussianRationalLowerBounds (lower subst_lower lower_congr product_lower)
open TerminalVacuumCyclotomicDivisorReadback
  (leadingOne subst_leadingOne value subst_value initial skip_zero skip_nondivisor multiply value_congr)
open TerminalVacuumCyclotomicFactor (factor subst_factor cofactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefixFactors (J z B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift J) ⟶ le one (var 0) ⟶ lower (factor (pred (var 0)) (Syn.shift z)) one (Syn.shift B))

def factors (k z B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift k)) ⟶ le one (var 0) ⟶ lower (factor (pred (var 0)) (Syn.shift z)) one (Syn.shift B))

private def invariant (k z B j : PTm n) : Fm PTm n :=
  leadingOne (stage k j) ⋏ lower (value k j z) one (pw B j)

ipra_subst prefixFactors [subst_factor,Syn.subst_shift,Syn.shift_subst]
ipra_subst factors [subst_factor,Syn.subst_shift,Syn.shift_subst]
ipra_subst invariant [subst_leadingOne,CyclotomicCompositeStage.subst_stage,subst_value,subst_lower,pw,subst_ap2,one]

private theorem factor_at (J z B j : PTm n) (caps : Γ ⊢[PRAAx] prefixFactors J z B)
    (small : Γ ⊢[PRAAx] lt j J) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] lower (factor (pred j) z) one B := by
  ipra_elim caps at j with [small,hj] using [prefixFactors,subst_factor,subst_lower]

private theorem step (k z B J j : PTm n) (here : Γ ⊢[PRAAx] lt j J) (endAt : Γ ⊢[PRAAx] le J (succ k))
    (hb : Γ ⊢[PRAAx] le one B) (hexact : Γ ⊢[PRAAx] cyclotomicExact k)
    (caps : Γ ⊢[PRAAx] prefixFactors J z B) (ih : Γ ⊢[PRAAx] invariant k z B j) :
    Γ ⊢[PRAAx] invariant k z B (succ j) := by
  have small := lt_of_lt_of_le here endAt
  let keep {Δ : List (Fm PTm n)} (read : Δ ⊢[PRAAx] stage k (succ j) ≐ stage k j)
      (base : Δ ⊢[PRAAx] le one B) (bound : Δ ⊢[PRAAx] invariant k z B j) :
      Δ ⊢[PRAAx] invariant k z B (succ j) :=
    .andI (lead_congr read.eqSymm bound.andE₁)
      (lower_congr (value_congr k (succ j) j z read).eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianBoundedInverseApartness.weaken_denominator _ one _ _ (pw_one_le base j)
          (pw_le_pw_exp base (le_succ_self j)) bound.andE₂))
  ipra_cases zero_or_succ j as [hj0,hjs] with [here,small,hb,hexact,caps,ih]
  · exact keep (skip_zero k j hj0) hb ih
  · have hj := Common.one_le_of_pos hjs
    ipra_cases zero_or_succ (rem (succ k) j) as [yes,no] with [here,small,hb,hexact,caps,ih,hj,hjs]
    · have smaller : _ ⊢[PRAAx] lt (pred j) k :=
        le_congr hjs (.eqRefl _) ((succ_monus_succ _ _).eqSymm.eqTrans small)
      have prev := exact_at_of k (pred j) hexact smaller
      have factorLead := phi_lead (pred j) prev
      let Δ := (rem (succ k) j ≐ zero) :: (j ≐ succ (pred j)) :: Γ
      have listRead : Δ ⊢[PRAAx] cyclotomicList (succ (pred j)) ≐ cyclotomicList j := by
        ipra_congr (cyclotomicList (var 0) : PTm 1) with [hjs.eqSymm] using [subst_cyclotomicList]
      have read := multiply k j z hj small yes ih.andE₁ (lead_congr listRead factorLead)
      have thisFactor := factor_at J z B j caps here hj
      exact .andI read.andE₁ (lower_congr read.andE₂.eqSymm (one_mul one) (pw_succ B j).eqSymm
        (product_lower _ _ _ _ _ _ (pw_one_le hb j) hb ih.andE₂ thisFactor))
    · exact keep (skip_nondivisor k j hj (Common.one_le_of_pos no)) hb ih

/-- Every prefix of the stored divisor product retains its leading
one and the corresponding power of the factor lower bound. -/
theorem prefix_floor (k z B J : PTm n) (hb : Γ ⊢[PRAAx] le one B) (endAt : Γ ⊢[PRAAx] le J (succ k))
    (hexact : Γ ⊢[PRAAx] cyclotomicExact k) (caps : Γ ⊢[PRAAx] prefixFactors J z B) :
    Γ ⊢[PRAAx] leadingOne (stage k J) ⋏ lower (value k J z) one (pw B J) := by
  have all : Γ ⊢[PRAAx] invariant k z B J := by
    ipra_induct_upto J (by simp [invariant,leadingOne,lower,RationalArgmin.rationalLE,le_QF]) using [subst_invariant]
    · have read := initial (Γ := Γ) k z
      exact .andI read.andE₁ (lower_congr read.andE₂.eqSymm (.eqRefl _) (pw_zero B).eqSymm
        GaussianSineProductHeadLower.lower_one)
    · let S (a : PTm n) := Syn.shift a
      let j : PTm (n+1) := var 0
      let prev := invariant (S k) (S z) (S B) j
      let Δ := lt j (S J) :: prev :: Γ.map Fm.shift
      have ready : Δ ⊢[PRAAx] cyclotomicExact (S k) := by
        simpa only [Δ,Fm.shift,Syn.shift,S,subst_cyclotomicExact] using hexact.shift.wk.wk
          (ψ := lt j (S J))
      have shifted : Δ ⊢[PRAAx] prefixFactors (S J) (S z) (S B) := by
        simpa only [Δ,Fm.shift,Syn.shift,S,subst_prefixFactors] using caps.shift.wk.wk
          (ψ := lt j (S J))
      have last : Δ ⊢[PRAAx] le (S J) (succ (S k)) := by
        simpa only [Δ,Fm.shift,Syn.shift,S,subst_le,PTm.subst_succ] using endAt.shift.wk.wk
          (ψ := lt j (S J))
      exact (step (S k) (S z) (S B) (S J) j (Prf.hyp0 : Δ ⊢[PRAAx] lt j (S J)) last
        (Order.shift_one_le hb).wk.wk ready shifted (Prf.hyp1 : Δ ⊢[PRAAx] prev) :
        Δ ⊢[PRAAx] invariant (S k) (S z) (S B) (succ j))
  exact all

/-- The full divisor product retains its lower bound at the computed
termination index, using exact divisions only at strictly smaller levels. -/
theorem cofactor_floor (k z B : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (hexact : Γ ⊢[PRAAx] cyclotomicExact k) (caps : Γ ⊢[PRAAx] factors k z B) :
    Γ ⊢[PRAAx] lower (cofactor k z) one (pw B (succ k)) :=
  (prefix_floor k z B (succ k) hb (le_refl _) hexact (by
    simpa only [prefixFactors,factors,Syn.shift,PTm.subst_succ] using caps)).andE₂

#print axioms prefix_floor
#print axioms cofactor_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicDivisorFloor
