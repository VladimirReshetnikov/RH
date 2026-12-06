import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairFineClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFineMeshRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCorrectedLeadingBound

/-! Independent physical scale and analytic radius requirements for
the two original source charts. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairScale

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderCorrectedLeadingBound (chartLeadingCap)
open PrimeRemainderFineMeshRadius (coarseFloor fineFloor)
open PrimeRemainderUniformCenterCap (cap)
open SignedGammaGeometricMoments (tailCoefficient)
open SignedGammaMomentBudget (order)
open SignedGammaPhysicalWindowClock (splitCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leadingCost (q d J K : PTm n) : PTm n :=
  splitCost K (fact K*chartLeadingCap q d J K)

private def sourceCost (q d J K : PTm n) : PTm n :=
  coarseFloor q d J one+leadingCost q d J K

def windowThreshold (q m d J K : PTm n) : PTm n :=
  one+one+two*(num 17+cap q d J+cap m d J)*(num 18*tailCoefficient K)

/-- A fixed floor for a. All its inputs can be chosen before either mesh. -/
def pairScaleFloor (q m d J b : PTm n) : PTm n :=
  let K := order (succ b)
  ((b+num 8)+succ m)+(succ (windowThreshold q m d J K)+(sourceCost q d J K+sourceCost m d J K))

/-- This additional fine mesh floor pays the physical vertex guard
and both exact chart-radius guards. -/
def pairFineExtra (q m d J a K : PTm n) : PTm n :=
  pw a (num 3)+(fineFloor q d J K+fineFloor m d J K)

theorem pair_scale_guards (q m d J b a : PTm n)
    (paid : Γ ⊢[PRAAx] le (pairScaleFloor q m d J b) a) :
    let K := order (succ b)
    let A := pw a (num 3)
    Γ ⊢[PRAAx] le (b+num 8) a ⋏ le (succ m) a ⋏
      lt (windowThreshold q m d J K) a ⋏
      le (coarseFloor q d J one) A ⋏ le (coarseFloor m d J one) A ⋏
      le (leadingCost q d J K) a ⋏ le (leadingCost m d J K) a := by
  intro K A
  let B := b+num 8
  let M := succ m
  let Z := succ (windowThreshold q m d J K)
  let F := sourceCost q d J K
  let G := sourceCost m d J K
  have hB : Γ ⊢[PRAAx] le B a :=
    le_trans (le_add_right B M) (le_trans (le_add_right _ _) paid)
  have hM : Γ ⊢[PRAAx] le M a :=
    le_trans (le_add_left M B) (le_trans (le_add_right _ _) paid)
  have hZ : Γ ⊢[PRAAx] le Z a :=
    le_trans (le_add_right Z (F+G)) (le_trans (le_add_left _ _) paid)
  have hCosts : Γ ⊢[PRAAx] le (F+G) a :=
    le_trans (le_add_left (F+G) Z) (le_trans (le_add_left _ _) paid)
  have hF := le_trans (le_add_right F G) hCosts
  have hG := le_trans (le_add_left G F) hCosts
  have positive := le_trans (Common.one_le_succ m) hM
  have power : Γ ⊢[PRAAx] le a A :=
    le_congr (pw_one a) (.eqRefl _) (pw_le_pw_exp positive (Common.one_le_succ (num 2)))
  exact .andI hB (.andI hM (.andI hZ
    (.andI (le_trans (le_add_right _ _) (le_trans hF power))
      (.andI (le_trans (le_add_right _ _) (le_trans hG power))
        (.andI (le_trans (le_add_left _ _) hF) (le_trans (le_add_left _ _) hG))))))

theorem pair_fine_extra_guards (q m d J a K Q : PTm n)
    (paid : Γ ⊢[PRAAx] le (pairFineExtra q m d J a K) Q) :
    Γ ⊢[PRAAx] le (pw a (num 3)) Q ⋏ le (fineFloor q d J K) Q ⋏ le (fineFloor m d J K) Q := by
  have charts := le_trans (le_add_left _ _) paid
  exact .andI (le_trans (le_add_right _ _) paid)
    (.andI (le_trans (le_add_right _ _) charts) (le_trans (le_add_left _ _) charts))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairScale
