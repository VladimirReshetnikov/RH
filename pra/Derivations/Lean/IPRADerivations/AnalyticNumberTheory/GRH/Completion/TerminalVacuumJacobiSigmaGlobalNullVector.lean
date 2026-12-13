import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalDataLaw

/-! Every nontrivial null vector forces a signed coincidence. Conversely the two fixed samples of K(Z,A) give an explicit nontrivial null vector. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalNullVector

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (zeroF oneF zero_fast one_fast multiply_zero_right)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name right_zero)
open TerminalVacuumJacobiSigmaDyadicKernel (same)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name)
open TerminalVacuumJacobiSigmaKernelInterpolate (linearF linear linear_name)
open TerminalVacuumJacobiSigmaKernelScalar (scaleF scale scale_name)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaZeroRatio (carries ratioF)
open TerminalVacuumJacobiSigmaZeroAction (action charts)
open TerminalVacuumJacobiSigmaKernelCoincidence (coincident witnesses)
open TerminalVacuumJacobiSigmaDyadicFibers (equal)
open TerminalVacuumJacobiSigmaZeroSeparation (zero_ne_one excludes_zero)
open TerminalVacuumJacobiSigmaGlobalSolve (solution solve unique)
open TerminalVacuumJacobiSigmaGlobalLagrange (valueF value)
open TerminalVacuumJacobiSigmaGlobalCompatibility (compatible necessary sufficient)
open TerminalVacuumJacobiSigmaPeakSection (cover)
local notation "RF" => ratioF kernelF
local notation "firstRatio" => TerminalVacuumJacobiSigmaZeroAction.first
local notation "secondRatio" => TerminalVacuumJacobiSigmaZeroAction.second
local notation "o" => ZT.ofNat zero
open TerminalVacuumJacobiSigmaGlobalSingularData (fits supports auxiliary forced complete)
open TerminalVacuumJacobiSigmaGlobalFreeSample (fallback realize)
open TerminalVacuumJacobiSigmaKernel (diagonal skew)
open TerminalVacuumJacobiSigmaKernelAddition (interpolate)
open TerminalVacuumJacobiSigmaGlobalKernel (classify)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nontrivial (f g : PR 2) (P Q : PTm n) :=
  neg (crossEquivalent f zeroF P zero) ⋎ neg (crossEquivalent g zeroF Q zero)

def nullPair (f g : PR 2) (P Q B d H : PTm n) (a b x y : ZT n) :=
  nontrivial f g P Q ⋏ fits f g zeroF zeroF P Q zero zero B d H a b x y

private theorem reverse_zero (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] crossEquivalent kernelF zeroF (kernel B d H o o a b) zero) :
    Γ ⊢[PRAAx] coincident B d H o o a b := by
  unfold coincident
  ipra_name_ring with [hz,skew B d H o o a b hB hd]

theorem regular_kernel (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] nontrivial kernelF kernelF (kernel B d H o o a b) (kernel B d H (halfPoint B) o a b) := by
  refine .orE (auxiliary B d H a b hB hd) (.orI₁ (.impI ?_)) (.orI₂ (.impI ?_))
  · have h := (classify B d H o o a b hB hd).andE₁.andE₁
    exact Prf.hyp1.impE (h.wk.wk.impE (reverse_zero B d H a b hB.wk.wk hd.wk.wk Prf.hyp0))
  · exact Prf.hyp1.impE ((classify B d H a b (halfPoint B) o hB.wk.wk hd.wk.wk).andE₁.andE₁.impE Prf.hyp0)

theorem construct (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hs : Γ ⊢[PRAAx] same B a b x y) :
    Γ ⊢[PRAAx] nullPair kernelF kernelF (kernel B d H o o a b)
      (kernel B d H (halfPoint B) o a b) B d H a b x y :=
  .andI (regular_kernel B d H a b hB hd)
    (.andI (kernel_name B d H o o a b hB hd) (.andI (kernel_name B d H (halfPoint B) o a b hB hd)
      (.andI (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (interpolate B d H a b a b hB hd))
        (diagonal B d H zero a b hB hd))
        (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (interpolate B d H x y a b hB hd))
          (equal B d H a b x y hB hd hs)))))

theorem necessary (f g : PR 2) (P Q B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (he : Γ ⊢[PRAAx] nullPair f g P Q B d H a b x y) :
    Γ ⊢[PRAAx] same B a b x y := by
  have z (r s : ZT n) : Γ ⊢[PRAAx] crossEquivalent (linearF zeroF zeroF) zeroF
      (linear zeroF zeroF zero zero B d H r s) zero := by
    ipra_name_ring with [origin_name B d H r s hB hd,half_name B d H r s hB hd]
      using [linearF,linear]
  have f0 := he.andE₂
  have ha := cross_trans _ _ _ _ _ _ f0.andE₂.andE₂.andE₁ (cross_symm _ _ _ _ (z a b))
  have hx := cross_trans _ _ _ _ _ _ f0.andE₂.andE₂.andE₂ (cross_symm _ _ _ _ (z x y))
  have k := TerminalVacuumJacobiSigmaGlobalKernel.split B d H a b x y hB hd
  have e := (classify B d H a b x y hB hd).andE₂.andE₂.andE₁
  refine .orE k Prf.hyp0 ?_
  have h := unique f g zeroF zeroF P Q zero zero B d H a b x y f0.andE₁.wk f0.andE₂.andE₁.wk
    (zero_fast _) (zero_fast _) hB.wk hd.wk (e.wk.impE
      (Γ := TerminalVacuumJacobiSigmaGlobalKernel.apartKernel B d H a b x y :: Γ) Prf.hyp0) ha.wk hx.wk
  exact .orE he.andE₁.wk (.botE _ (Prf.hyp0.impE h.andE₁.wk)) (.botE _ (Prf.hyp0.impE h.andE₂.wk))

#print axioms regular_kernel
#print axioms construct
#print axioms necessary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalNullVector
