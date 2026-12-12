import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDualConstant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitWordMotion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitSweep

/-! A single free direction with nonzero trace forces the entire
Fourier sum to vanish. The translations of the whole list are
permutations even when several words give the same matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (args subst_args)
open SpreadClassMass (unitPhase subst_unitPhase)
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (natScale subst_natScale)
open GaussianRationalHorner (qzero subst_qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem flat (j p : PTm n) :
    Γ ⊢[PRAAx] rem (zero + zero*j) p ≐ zero :=
  (congrAp2 remF ((zero_add _).eqTrans (zero_mul _)) (.eqRefl _)).eqTrans (rem_zero _)

theorem dual_line (J : PTm 3) (p N s m q a B z i k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (pw p q)) (hk : Γ ⊢[PRAAx] lt k (pw p q)) :
    Γ ⊢[PRAAx] affineLine (probe (dualCode J)) advance p i (pairT k (radixData p q z))
      (pairT (args p N s a) (payload p N s m B z)) (dualValue J p N s a B z i) zero
      (tracePair p N s a (layout J p N s k z)) zero := by
  unfold affineLine
  ipra_enter [hj] with [hp,hi,hk] using [subst_args,subst_payload,subst_radixData,
    subst_dualValue,subst_layout,subst_tracePair,subst_unitPhase]
  refine (congrInst2 _ (advance_at _ _ _ _ _ _) (.eqRefl _)).eqTrans
    ((dual_probe _ _ _ _ _ _ _ _ _ hp).eqTrans ?_)
  ipra_rw [flat] using [subst_unitPhase]
  exact phase_congr _ (dual_step _ _ _ _ _ _ _ _ _ _ _ hp hi hk)

theorem dual_vanishes (J : PTm 3) (p N s m q a B z k : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (hk : Γ ⊢[PRAAx] lt k (pw p q))
    (ne : Γ ⊢[PRAAx] neg (tracePair p N s a (layout J p N s k z) ≐ zero)) :
    Γ ⊢[PRAAx] fourier (dualCode J) p N s a (pw p q) (payload p N s m B z) ≐ qzero := by
  refine orbit_zero (probe (dualCode J)) advance retreat (pw p q) p (pairT k (radixData p q z))
    (pairT (args p N s a) (payload p N s m B z)) (le_trans Common.one_le_two f.andE₁)
    (word_motions _ _ _ _ f.andE₁) ?_
  ipra_enter [hi] with [f,hk,ne] using [subst_field,neg,subst_layout,subst_tracePair,
    subst_radixData,subst_payload,subst_args,subst_qzero]
  exact sweep _ _ _ _ _ _ _ _ _ _ f.andE₂.andE₂ (pair_lt _ _ _ _ _ f.andE₁)
    (le_trans Common.one_le_two f.andE₁) ne (dual_line _ _ _ _ _ _ _ _ _ _ _ f.andE₁ hi hk)

private theorem dual_zero (J : PTm 3) (p N s m q a B z k : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (hk : Γ ⊢[PRAAx] lt k (pw p q))
    (nz : Γ ⊢[PRAAx] neg (fourier (dualCode J) p N s a (pw p q) (payload p N s m B z) ≐ qzero)) :
    Γ ⊢[PRAAx] tracePair p N s a (layout J p N s k z) ≐ zero := by
  ipra_cases (eq_or_ne (tracePair p N s a (layout J p N s k z)) zero) as [hit,miss] with [f,hk,nz]
  · exact hit
  · exact .botE _ (nz.impE (dual_vanishes _ _ _ _ _ _ _ _ _ _ f hk miss))

theorem dual_support (J : PTm 3) (p N s m q a B z : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (nz : Γ ⊢[PRAAx] neg (fourier (dualCode J) p N s a (pw p q) (payload p N s m B z) ≐ qzero)) :
    Γ ⊢[PRAAx] annihilates J p N s q a z := by
  unfold annihilates
  ipra_enter [hk] with [f,nz] using [subst_field,neg,subst_layout,subst_tracePair,
    subst_fourier,subst_payload,subst_qzero]
  exact dual_zero _ _ _ _ _ _ _ _ _ _ f hk nz

#print axioms dual_line
#print axioms dual_vanishes
#print axioms dual_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
