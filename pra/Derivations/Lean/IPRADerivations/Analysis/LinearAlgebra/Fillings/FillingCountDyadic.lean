import IPRADerivations.Analysis.LinearAlgebra.Fillings.FillingCountBound
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlocks
import IPRADerivations.Foundations.DyadicGain

/-! # A dyadic bound on retained fillings

A diagram of d columns of height at most N has at most N·d boxes.
Allowing q bits per box bounds the number of retained fillings whenever
each ambient dimension is at most q. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.FillingCountBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short (heights)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction (retainedFillingCount)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open GaussianFillingAction (dimensions heightSum)
open GaussianFillingBlocks (diagram diagram_dimensions diagram_heights)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d N q : PTm n}

open private heightBody from IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDiagramRows in
theorem total_height_le (h : Γ ⊢[PRAAx] heights D d N) :
    Γ ⊢[PRAAx] le (heightSum D d) (N*d) := by
  refine le_congr (.eqRefl _) (mul_comm d N) (sum_le_uniform_bound heightBody ?_)
  simpa [heightBody,inst2,heights] using h

theorem retained_count_dyadic (hd : Γ ⊢[PRAAx] dimensions D d q) (hh : Γ ⊢[PRAAx] heights D d N) :
    Γ ⊢[PRAAx] le (retainedFillingCount D d) (pw two (q*N*d)) := by
  refine le_trans (retained_count_le hd) (le_trans (pw_le_pw _ (amplitude_absorb q)) ?_)
  ipra_rw [pw_pow,mul_assoc q N d]
  exact pw_le_pw_exp Common.one_le_two (mul_le_mul_left q (total_height_le hh))

theorem diagram_dyadic (g : PTm 2) (f W N q x : PTm n) (hN : Γ ⊢[PRAAx] le N q) :
    Γ ⊢[PRAAx] le (retainedFillingCount (diagram g f W N q x) (f*W)) (pw two (q*q*(f*W))) :=
  le_trans (retained_count_dyadic (diagram_dimensions g f W N q x) (diagram_heights g f W N q x))
    (pw_le_pw_exp Common.one_le_two (mul_le_mul_right (f*W) (mul_le_mul_left q hN)))

#print axioms total_height_le
#print axioms retained_count_dyadic
#print axioms diagram_dyadic

end LeanProofs.IPRA.Analysis.FillingCountBound
