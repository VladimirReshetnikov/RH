import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelAddition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroReciprocal

/-! A factorization at the double point. Both factors of the right-hand side are names without inverses at the variable address. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDoubleFactor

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
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)
open GaussianNameArithmetic (addF addData add_fast)
open GaussianNameRingLaws (negativeF negativeData)
open TerminalVacuumJacobiSigmaZeroReciprocal (recovery recover)
open TerminalVacuumJacobiSigmaKernelDeterminant (term_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cofactorF := addF sigmaF (multiplyF sigmaF columnF)

def cofactor (B d H : PTm n) (a b : ZT n) :=
  addData (sigma B d H (a+a+a) (b+b+b))
    (multiplyData sigmaF columnF (sigma B d H a b) (originColumn B d H (a+a) (b+b)))

theorem cofactor_name (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN cofactorF (cofactor B d H a b) :=
  add_fast _ _ _ _ (sigma_name _ _ _ _ _ hB hd)
    (multiply_fast _ _ _ _ (sigma_name _ _ _ _ _ hB hd) (origin_name _ _ _ _ _ hB hd))

theorem factor (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF sigmaF cofactorF) termF
      (multiplyData sigmaF cofactorF (sigma B d H a b) (cofactor B d H a b))
      (term B d H (a+a) (b+b) a b) := by
  have h := sigma_congr B d H a b (a+a-a) (b+b-b) hB hd (by ipra_lc) (by ipra_lc)
  have hs := sigma_name B d H (a+a+a) (b+b+b) hB hd
  have z := cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross hs h)
    (addition B d H (a+a) (b+b) a b hB hd)
  ipra_name_ring with [z,hs,sigma_name B d H a b hB hd,square_name B d H (a+a) (b+b) hB hd,
    origin_name B d H (a+a) (b+b) hB hd,origin_name B d H a b hB hd]
    using [kernelF,cofactorF,cofactor,termF,term,detF,det,square]

#print axioms cofactor_name
#print axioms factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDoubleFactor
