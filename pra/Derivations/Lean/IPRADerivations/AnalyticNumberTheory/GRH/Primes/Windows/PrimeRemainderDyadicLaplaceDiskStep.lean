import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicLaplaceStep
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCauchyDiskCaps

/-! Two supplied disk comparisons now give the finite positive-step
conclusion for the literal dyadic prime-remainder Laplace quadrature. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDyadicLaplaceDiskStep

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalExponentialTail (cutoff)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nearAt nearRows sourceReady weightBody argumentBody positive_grid)
open PrimeRemainderDyadicLaplaceStep (rightCovered shortShift dyadic_finite_step)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients defectCircle caps_from_disk_comparisons)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPositiveLaplaceDisk (diskPrefix disk_prefix_cap)
open PrimeRemainderPositiveLaplaceMoments (shiftedPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem near_prefix (g : Grid) (M N x : PTm n) (hMN : Γ ⊢[PRAAx] le M N)
    (h : Γ ⊢[PRAAx] nearRows g N x) : Γ ⊢[PRAAx] nearRows g M x := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  have leN : Δ ⊢[PRAAx] le (Syn.shift M) (Syn.shift N) := by
    simpa only [Δ,Fm.shift,subst_le,Syn.shift] using hMN.shift.wk
  exact h.allOpen.wk.impE (lt_of_lt_of_le Prf.hyp0 leN)

/-- For the exact original grid, the germ cap on the large circle and
finite-quadrature defect cap on the small circle give the uniform complex
Taylor bound on the shorter window and its paid scalar exponential tail. -/
theorem finite_step_from_disks (g : Grid) (M N x B K p k C d z : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g N x)
    (shift : Γ ⊢[PRAAx] shortShift g x) (cover : Γ ⊢[PRAAx] rightCovered g M x K)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hz : Γ ⊢[PRAAx] bounded z one one) :
    let f := weightBody g
    let h := argumentBody g
    let t := binaryLength (B+one)
    let J := cutoff K t
    (Γ ⊢[PRAAx] le J (succ d)) →
    (Γ ⊢[PRAAx] canonicalCoefficients C d J) →
    (Γ ⊢[PRAAx] le (num 4*J) p) →
    (Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (num 4) one) B one) →
    (Γ ⊢[PRAAx] defectCircle (buffer f h d N x) C (radiusPoint one (num 8)) one (unit p)) →
    (Γ ⊢[PRAAx] bounded (diskPrefix f h M J x z) (two*(B+one)) one ⋏
      distanceBounded (shiftedPrefix f h M (J+k) x) (shiftedPrefix f h M J x) one one) := by
  intro f h t J hd hcan paid outer inner
  have full := positive_grid g N x hs hn
  have caps := caps_from_disk_comparisons f h N J x C d B p hd hC hcan full.andE₁ full.andE₂ outer inner
  have step := dyadic_finite_step g M N x B K p k hMN hs hn shift cover paid caps
  have sub := positive_grid g M x hs (near_prefix g M N x hMN hn)
  exact .andI (disk_prefix_cap f h M J x z (two*(B+one)) sub.andE₁ sub.andE₂ hz step.andE₁) step.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDyadicLaplaceDiskStep
