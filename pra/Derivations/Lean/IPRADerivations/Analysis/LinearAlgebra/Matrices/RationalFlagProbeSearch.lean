import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagProbeBit
import IPRADerivations.Foundations.LeastBoundedWitness

/-! # Find the first position at which the two flag characters disagree

The bound itself is the return value for agreement, including when
the list of tests is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open LeanProofs.IPRA.Foundations.LeastBoundedWitness (NoW accepted_of_lt least_all mu_le sentinel_iff)
open LeanProofs.IPRA.Search (mu)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B u s j h : PTm n}

def probeInput (A B u h : PTm n) := pairT A (pairT B (pairT u h))

ipra_subst probeInput

def probeBody : PTm 2 :=
  let y := sndT (var 1)
  let z := sndT y
  probeBit (fstT (var 1)) (fstT y) (fstT z) (var 0) (sndT z)

def failedProbe (A B u s h : PTm n) := mu probeBody s (probeInput A B u h)

ipra_subst failedProbe [mu,subst_ap2,subst_probeInput]

theorem probeBody_at (A B u j h : PTm n) :
    Γ ⊢[PRAAx] inst2 probeBody j (probeInput A B u h) ≐ probeBit A B u j h := by
  change Γ ⊢[PRAAx] Syn.subst ![j,probeInput A B u h] probeBody ≐ _
  simp only [probeBody,subst_probeBit,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [probeInput,subst_probeBit]

theorem probe_of_nonzero (ok : Γ ⊢[PRAAx] neg (inst2 probeBody j (probeInput A B u h) ≐ zero)) :
    Γ ⊢[PRAAx] fieldProbe A B u j h := by
  apply probe_of_bit
  exact (probe_bit_cases A B u j h).orE
    (.botE _ (ok.wk.impE ((probeBody_at _ _ _ _ _).eqTrans Prf.hyp0))) Prf.hyp0

theorem nonzero_of_probe (ok : Γ ⊢[PRAAx] fieldProbe A B u j h) :
    Γ ⊢[PRAAx] neg (inst2 probeBody j (probeInput A B u h) ≐ zero) := by
  have e := (probeBody_at _ _ _ _ _).eqTrans (bit_of_probe ok)
  exact .impI (succ_ne_zero (e.wk.eqSymm.eqTrans Prf.hyp0))

theorem tested_prefix (A B u s h : PTm n) :
    Γ ⊢[PRAAx] fieldProbes A B u (failedProbe A B u s h) h := by
  have rows := (least_all (Γ := Γ) (f := probeBody) s (probeInput A B u h)).allOpen
  unfold fieldProbes
  ipra_enter [pos] using [subst_fieldProbe,subst_failedProbe]
  simp only [Syn.shift,subst_probeInput,subst_ap2,mu] at rows
  exact probe_of_nonzero (rows.wk.impE pos)

theorem tested_all (A B u s h : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (failedProbe A B u s h ≐ s) (fieldProbes A B u s h) := by
  refine Prf.iffI ?_ ?_
  · ipra_enter [e]
    have rows := (tested_prefix (Γ := (failedProbe A B u s h ≐ s) :: Γ) A B u s h)
    ipra_rw [e] at rows using [subst_fieldProbes]
    exact rows
  · ipra_enter [ok]
    apply (sentinel_iff (f := probeBody) s (probeInput A B u h)).iffMpr
    unfold NoW
    ipra_enter [pos] with [ok] using [neg,subst_inst2,subst_probeInput,subst_fieldProbes]
    apply nonzero_of_probe
    ipra_elim ok at (var 0) with [pos] using [fieldProbes,subst_fieldProbe]

theorem first_failure (bad : Γ ⊢[PRAAx] neg (failedProbe A B u s h ≐ s)) :
    let j := failedProbe A B u s h
    Γ ⊢[PRAAx] lt j s ⋏ neg (fieldProbe A B u j h) := by
  have pos := Order.lt_of_le_of_ne (mu_le (f := probeBody) s (probeInput A B u h)) bad
  exact .andI pos (.impI ((nonzero_of_probe Prf.hyp0).impE (accepted_of_lt pos.wk)))

#print axioms probeBody_at
#print axioms tested_prefix
#print axioms tested_all
#print axioms first_failure

end LeanProofs.IPRA.Analysis.RationalTailSystem
