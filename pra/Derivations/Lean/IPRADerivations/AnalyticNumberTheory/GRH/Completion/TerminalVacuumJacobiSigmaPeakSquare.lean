import IPRADerivations.Analysis.Names.Apartness.GaussianNamedApartnessTightness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelBase

/-! The square of a Gaussian point name vanishes only at zero. Tightness converts the exclusion of each finite reciprocal into equality. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakSquare

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameReciprocal (apart name_fast product_one)
open GaussianNameRingLaws (zeroF)
open GaussianNamedApartnessTightness (of_no_apart)
open TerminalVacuumJacobiSigmaZeroSeparation (zero_ne_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem excludes (f : PR 2) (x k : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x)
    (hz : Γ ⊢[PRAAx] crossEquivalent (multiplyF f f) zeroF (multiplyData f f x x) zero)
    (ha : Γ ⊢[PRAAx] apart f k x) : Γ ⊢[PRAAx] Fm.bot := by
  apply (zero_ne_one zero zero).impE
  ipra_name_ring with [hz,hf,name_fast _ _ _ hf ha,product_one _ _ _ hf ha]

theorem square_zero (f : PR 2) (x : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x)
    (hz : Γ ⊢[PRAAx] crossEquivalent (multiplyF f f) zeroF (multiplyData f f x x) zero) :
    Γ ⊢[PRAAx] crossEquivalent f zeroF x zero := by
  apply of_no_apart f x hf
  refine .allI ?_
  have h : Γ.map Fm.shift ⊢[PRAAx] pointCN f (Syn.shift x) := by
    simpa [Fm.shift,Syn.shift] using hf.shift
  have z : Γ.map Fm.shift ⊢[PRAAx] crossEquivalent (multiplyF f f) zeroF
      (multiplyData f f (Syn.shift x) (Syn.shift x)) zero := by
    simpa [Fm.shift,Syn.shift] using hz.shift
  exact .impI (excludes f (Syn.shift x) (var 0) h.wk z.wk Prf.hyp0)

#print axioms square_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakSquare
