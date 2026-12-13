import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableUnique
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableChart

/-! Replace every witness by the computed coordinates over the same basis, with no rank condition on the action itself. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open RationalPrimeValuation (nonzero subst_nonzero ratio subst_ratio congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product determinant_product)
open TerminalIndexedMatrix (lift subst_lift refl symm compose assoc trans mul same sameRow lift_product)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalLatticeSpan (coords subst_coords solved equal_det)
open TerminalWeightedOrbit (maps subst_maps)
open TerminalWeightedScalar (matrix row get subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fits (p a b A B m : PTm n) :=
  nonzero (determinant B m) ⋏ paid p a b (action A B m) m
ipra_subst fits [subst_nonzero,subst_determinant,subst_paid,subst_action]

theorem canonical (p a b A B U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] certificate p a b A B U m) :
    Γ ⊢[PRAAx] fits p a b A B m := by
  have e := unique p A B U m hp h.andE₁ h.andE₂.andE₁
  have w := (matrix_iff p a b U m hp).iffMp h.andE₂.andE₂
  exact .andI h.andE₁ ((matrix_iff p a b (action A B m) m hp).iffMpr
    (change_prices p (ratio p a b) _ _ m e w))

theorem canonical_iff (p a b A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (chart p a b A B m) (fits p a b A B m) := by
  refine .andI ?_ ?_
  · ipra_enter [h] with [hp]
    ipra_obtain t := h with [hp] using [subst_prime,subst_certificate,subst_fits]
    exact canonical _ _ _ _ _ _ _ hp t
  · ipra_enter [h] with [hp]
    refine .exI (action A B m) ?_
    simp only [subst_certificate,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact .andI h.andE₁ (.andI (computed p A B m hp h.andE₁) h.andE₂)

theorem invariant_iff (p a b A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (invariant p (TerminalIndexSplit.dilate (ratio p a b) A m) B m)
      (fits p a b A B m) := by
  have i := chart_iff p a b A B m hp
  have j := canonical_iff p a b A B m hp
  exact .andI (.impI (j.wk.iffMp (i.wk.iffMp .hyp0))) (.impI (i.wk.iffMpr (j.wk.iffMpr .hyp0)))

#print axioms canonical
#print axioms canonical_iff
#print axioms invariant_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
