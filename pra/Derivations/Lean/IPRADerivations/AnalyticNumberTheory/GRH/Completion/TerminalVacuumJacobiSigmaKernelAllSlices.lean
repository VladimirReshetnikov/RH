import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelFibers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaChartModulus

/-! A single multiplier transports both kernel orientations at once, uniformly over the entire signed mesh. The two auxiliary addresses are quantified after the multiplier is fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelAllSlices

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameReciprocal (apart name_fast product_one)
open GaussianNameRingLaws (oneF multiply_associative)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaZeroAction (action charts)
open TerminalVacuumJacobiSigmaZeroRatio (ratioF ratio carries)
open TerminalVacuumJacobiSigmaPeakSection (squareCost rowCost cover)
open TerminalVacuumJacobiSigmaPeakEither (here there)
open TerminalVacuumJacobiSigmaZeroReciprocal (recovery recover)
local notation "o" => ZT.ofNat zero
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode subst_decode)
open GaussianNameEquivalence (subst_crossEquivalent)
open GaussianEuclideanDistanceName (subst_pointCN)
open GaussianNameArithmetic (subst_multiplyData)
open TerminalVacuumJacobiSigmaChartModulus (subst_sigma)
open TerminalVacuumJacobiSigmaZeroActionUnit (invertible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst square [subst_sigma,subst_multiplyData]
ipra_subst kernel [subst_sigma,subst_multiplyData,ZT.subst_add,ZT.subst_sub]
ipra_subst carries [subst_crossEquivalent,subst_multiplyData]
ipra_subst action [subst_pointCN,halfPoint,ZT.subst_neg,ZT.subst_ofNat]

def slices (f : PR 2) (B d H R : PTm n) (a b x y : ZT n) (u v : ZT n) :=
  carries f kernelF R (kernel B d H a b u v) (kernel B d H x y u v) ⋏
    carries f kernelF R (kernel B d H u v a b) (kernel B d H u v x y)

ipra_subst slices

def uniform (f : PR 2) (B d H R : PTm n) (a b x y : ZT n) : Fm PTm n :=
  let sh := fun (x : PTm n) => Syn.shift (Syn.shift x)
  let w := fun (x : ZT n) => (x.subst (fun i => var i.succ)).subst (fun i => var i.succ)
  .all (.all (slices f (sh B) (sh d) (sh H) (sh R) (w a) (w b) (w x) (w y)
    (decode (var 1)) (decode (var 0))))

theorem simultaneous (f : PR 2) (B d H R : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] action f B d H R a b x y) :
    Γ ⊢[PRAAx] uniform f B d H R a b x y := by
  unfold uniform
  ipra_enter with [hB,hd,h] using [subst_action,subst_slices,subst_decode]
  exact .andI (TerminalVacuumJacobiSigmaZeroMultiplier.left f _ _ _ _ _ _ _ _ _ _ hB hd h)
    (TerminalVacuumJacobiSigmaZeroMultiplier.right f _ _ _ _ _ _ _ _ _ _ hB hd h)

#print axioms simultaneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelAllSlices
