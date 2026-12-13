import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalLagrange

/-! Every linear combination of the origin and half-period columns is reconstructed by its samples at arbitrary separated nodes. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalReproduction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (zeroF oneF negativeF negativeData)
open GaussianNameReciprocal (nameF nameData name_fast product_one)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name diagonal skew)
open TerminalVacuumJacobiSigmaDyadicKernel (same)
open TerminalVacuumJacobiSigmaGlobalKernel (height classify)
open TerminalVacuumJacobiSigmaGlobalCardinals (first second inverse cardF cardinals nodes reciprocal)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open TerminalVacuumJacobiSigmaGlobalLagrange (value valueF reconstruction regular reproduce)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name)
open TerminalVacuumJacobiSigmaKernelInterpolate (linearF linear linear_name)
open TerminalVacuumJacobiSigmaKernelScalar (scaleF scale scale_name)
open TerminalVacuumJacobiSigmaKernel (square square_name right_zero)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

theorem origin (B d H : PTm n) (a b x y r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    let C := originColumn B d H
    Γ ⊢[PRAAx] crossEquivalent columnF (valueF columnF columnF)
      (C r s) (value columnF columnF (C a b) (C x y) B d H a b x y r s) := by
  intro C
  let t := halfPoint B
  have e := reproduce B d H a b x y r s t o hB hd hn
  unfold reconstruction at e
  have h := cardinals B d H a b x y r s hB hd hn
  ipra_name_ring with [scale_name B d H hB hd,h.andE₁,h.andE₂,
    kernel_name B d H a b t o hB hd,kernel_name B d H x y t o hB hd,
    skew B d H r s t o hB hd,skew B d H a b t o hB hd,skew B d H x y t o hB hd,e]
    using [valueF,value,columnF,originColumn]

theorem half (B d H : PTm n) (a b x y r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    let C := halfColumn B d H
    Γ ⊢[PRAAx] crossEquivalent columnF (valueF columnF columnF)
      (C r s) (value columnF columnF (C a b) (C x y) B d H a b x y r s) := by
  intro C
  have e := reproduce B d H a b x y r s o o hB hd hn
  unfold reconstruction at e
  have h := cardinals B d H a b x y r s hB hd hn
  ipra_name_ring with [scale_name B d H hB hd,h.andE₁,h.andE₂,
    square_name B d H a b hB hd,square_name B d H x y hB hd,
    cross_symm _ _ _ _ (right_zero B d H r s hB hd),
    right_zero B d H a b hB hd,right_zero B d H x y hB hd,e]
    using [valueF,value,columnF,halfColumn]

def identity (f g : PR 2) (U V B d H : PTm n) (a b x y r s : ZT n) :=
  let L := linear f g U V B d H
  let F := linearF f g
  crossEquivalent F (valueF F F) (L r s) (value F F (L a b) (L x y) B d H a b x y r s)

theorem recover (f g : PR 2) (U V B d H : PTm n) (a b x y r s : ZT n)
    (hU : Γ ⊢[PRAAx] pointCN f U) (hV : Γ ⊢[PRAAx] pointCN g V)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    Γ ⊢[PRAAx] identity f g U V B d H a b x y r s := by
  have h := cardinals B d H a b x y r s hB hd hn
  unfold identity
  ipra_name_ring with [hU,hV,h.andE₁,h.andE₂,
    origin_name B d H a b hB hd,origin_name B d H x y hB hd,
    half_name B d H a b hB hd,half_name B d H x y hB hd,
    origin B d H a b x y r s hB hd hn,half B d H a b x y r s hB hd hn]
    using [linearF,linear,valueF,value]

#print axioms origin
#print axioms half
#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalReproduction
