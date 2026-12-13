import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousTest

/-! Induct on the number of variables simultaneously for every degree
below the radix. Specializing gives the homogeneous expansion of the pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem homogeneous_all (f : PTm 2) (x b N : PTm n) :
    Γ ⊢[PRAAx] allDegrees f x b N := by
  ipra_induct_upto N using [subst_allDegrees]
  · refine Foundations.BoundedReflection.all_intro (homogeneousTest f) ?_
    ipra_enter [_hk] using [subst_pairT]
    exact homogeneous_test_intro _ _ _ _ _ (homogeneous_empty _ _ _ _)
  · ipra_step [ih,_hi] using [subst_allDegrees]
    refine Foundations.BoundedReflection.all_intro (homogeneousTest f) ?_
    ipra_enter [hk] with [ih] using [subst_pairT,subst_allDegrees]
    exact homogeneous_test_intro _ _ _ _ _ (homogeneous_step _ _ _ _ _ ih hk)

theorem homogeneous_expansion (f : PTm 2) (x b N k : PTm n) (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] homogeneous f x b N k ≐
      GaussianScalarExponentialDiagonal.coefficient (GaussianRationalFiniteSum.sum f N x) k :=
  all_degrees_at _ _ _ _ _ (homogeneous_all _ _ _ _) hk

theorem homogeneous_transpose (M m N U b x y k : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] homogeneous pairingBody (bilinearData M m x y) b N k ≐
      homogeneous pairingBody (bilinearData (sparseTranspose M m N U) N y x) b U k :=
  (homogeneous_expansion _ _ _ _ _ hk).eqTrans
    ((exponential_pairing_transpose _ _ _ _ _ _ _ h).eqTrans
      (homogeneous_expansion _ _ _ _ _ hk).eqSymm)

#print axioms homogeneous_all
#print axioms homogeneous_expansion
#print axioms homogeneous_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
