import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDifference

/-! A nonzero difference of slopes gives one and only one
agreement of the translated functionals. Read the corresponding
phase as the rational kernel centered at that residue. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.DiophantineNumberTheory.ThueGrid (rem_cancel)
open SpreadClassMass (residue_cases unitPhase unit_hit unit_miss phase_res)
open SpreadClassMass (subst_unitPhase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem common_shift (p c u v : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] unitPhase p (rem (c+u) p) (rem (c+v) p) ≐
      unitPhase p (rem u p) (rem v p) := by
  have pos := Common.pos_of_two_le hp
  ipra_cases (eq_or_ne (rem (c+v) p) (rem (c+u) p)) as [hit,miss] with [hp,pos]
  · exact (unit_hit _ _ _ hp hit).eqTrans (unit_hit _ _ _ hp (rem_cancel pos hit)).eqSymm
  · refine (unit_miss _ _ _ miss).eqTrans (Prf.eqSymm (unit_miss _ _ _ ?_))
    exact .impI (miss.wk.impE (rem_add_congr pos.wk (.eqRefl (rem c p)) .hyp0))

theorem slope_phase (p a b x y j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] unitPhase p (rem (b+y*j) p) (rem (a+x*j) p) ≐
      unitPhase p (delta p b a) (rem (delta p x y * j) p) := by
  have h := common_shift p (a+y*j) (delta p b a) (delta p x y * j) hp
  have e := Euler.rem_small hp (show Γ ⊢[PRAAx] lt (delta p b a) p from Euler.rem_lt hp _)
  ipra_rw [shift_offset p a b (y*j) hp,shift_slope p a x y j hp,e] at h using [subst_unitPhase]
  exact h

theorem phase_point (p a b x y j : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hx : Γ ⊢[PRAAx] lt x p) (hy : Γ ⊢[PRAAx] lt y p) (ne : Γ ⊢[PRAAx] neg (x ≐ y))
    (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] unitPhase p (rem (b+y*j) p) (rem (a+x*j) p) ≐
      unitPhase p (PowerResidue.res (delta p x y) p (delta p b a)) j :=
  (slope_phase _ _ _ _ _ _ pr.andE₁).eqTrans
    (phase_res _ _ _ _ pr.andE₁ (unit_delta _ _ _ pr hx hy ne) (Euler.rem_lt pr.andE₁ _) hj)

#print axioms slope_phase
#print axioms phase_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
