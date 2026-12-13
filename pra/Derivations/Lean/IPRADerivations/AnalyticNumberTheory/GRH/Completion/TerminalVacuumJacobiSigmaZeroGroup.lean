import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroReflection

/-! The zeros form an additive subgroup. The lattice isolation radius translates unchanged to every zero and its lattice translates. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroGroup

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameReciprocal (apart name_fast product_one)
open GaussianNameRingLaws (zeroF)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name)
open TerminalVacuumJacobiSigmaKernelDeterminant (termF term detF det)
open TerminalVacuumJacobiSigmaKernelAddition (addition)
open TerminalVacuumJacobiSigmaKernelScalar (scale_name)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)
open TerminalVacuumJacobiSigmaPeakColumns (originCost columns)
open TerminalVacuumJacobiSigmaZeroSeparation (excludes_zero)
open TerminalVacuumJacobiSigmaZeroShift (pivot)
open TerminalVacuumJacobiSigmaPeakSquare (square_zero)
open GaussianNameRingLaws (multiply_zero_left multiply_zero_right)
open TerminalVacuumJacobiSigmaZeroReflection (from_sum from_difference)
open TerminalVacuumJacobiSigmaLatticeIsolation (near zero_only zero_iff)
open TerminalVacuumJacobiSigmaLatticeDistance (atPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem add (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] vanishes B d H a b)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s) :
    Γ ⊢[PRAAx] vanishes B d H (a+r) (b+s) := by
  have t := sigma_congr B d H (a+r-r) (b+s-s) a b hB hd (by ipra_lc) (by ipra_lc)
  exact from_difference B d H (a+r) (b+s) r s hB hd hz (cross_trans _ _ _ _ _ _ t ha)

theorem sub (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] vanishes B d H a b)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s) :
    Γ ⊢[PRAAx] vanishes B d H (a-r) (b-s) := by
  have t := sigma_congr B d H (a-r+r) (b-s+s) a b hB hd (by ipra_lc) (by ipra_lc)
  exact from_sum B d H (a-r) (b-s) r s hB hd hz (cross_trans _ _ _ _ _ _ t ha)

theorem translate (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s) :
    Γ ⊢[PRAAx] Fm.iff (vanishes B d H a b) (vanishes B d H (a+r) (b+s)) ⋏
      Fm.iff (vanishes B d H a b) (vanishes B d H (a-r) (b-s)) :=
  .andI (.andI (.impI (add B d H a b r s hB.wk hd.wk Prf.hyp0 hz.wk))
      (.impI (from_sum B d H a b r s hB.wk hd.wk hz.wk Prf.hyp0)))
    (.andI (.impI (sub B d H a b r s hB.wk hd.wk Prf.hyp0 hz.wk))
      (.impI (from_difference B d H a b r s hB.wk hd.wk hz.wk Prf.hyp0)))

theorem translated_isolation (B d H : PTm n) (a b r s u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hH : Γ ⊢[PRAAx] le one H)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s)
    (small : Γ ⊢[PRAAx] near B d H (a-r) (b-s) u v) :
    Γ ⊢[PRAAx] Fm.iff (vanishes B d H a b) (atPoint B (a-r) (b-s) u v) := by
  have e := (translate B d H a b r s hB hd hz).andE₂
  have f := zero_iff B d H (a-r) (b-s) u v hB hd hH small
  exact .andI (.impI (f.andE₁.wk.impE (e.andE₁.wk.impE Prf.hyp0)))
    (.impI (e.andE₂.wk.impE (f.andE₂.wk.impE Prf.hyp0)))

#print axioms add
#print axioms sub
#print axioms translate
#print axioms translated_isolation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroGroup
