import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalGramBridge

/-! # Best filtered bound for one Gram determinant

Split the basis B after u columns. On the row lattice restricted by
the last c columns, choose the last Smith exponent of the first block.
This shift attains the maximum gain. The entire remaining loss is
measured on the c auxiliary columns of the kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalGramDefect

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalPrimeValuation (nonzero value)
open RationalMatrixAlgebra (matMul)
open RationalBlockMatrices (subMat)
open RationalLocalLattice (hasFullColRank filteredRowBasis rowLatticeVal)
open RationalLocalOptimalCarry (filteredStackGain)
open RationalLocalDefect (stabilizeExp filteredKernelMat quotientStackMat
  filtered_stack_defect_eq filteredStackGain_le_stabilized
  filteredStackGain_stabilizes_at_exp quotientStackMat_val_eq)
open RationalLocalGramBridge (gram_value_eq_hcat_subMat)
open PolynomialBisection (zle_refl zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bestShift (p T B M u c : PTm n) :=
  let N := u+c
  let Y := subMat B zero zero N u
  let Z := subMat B zero u N c
  stabilizeExp p (matMul (filteredRowBasis p T Z M N c) Y N N u) N u

def kernelLoss (p T B M u c : PTm n) :=
  let N := u+c
  let Y := subMat B zero zero N u
  let Z := subMat B zero u N c
  value p (determinant (matMul (filteredKernelMat p T Y Z M u c) Z c N c) c)

def gramGain (p T B M u c : PTm n) (k : ZT n) :=
  filteredStackGain p T (subMat B zero zero (u+c) u) (subMat B zero u (u+c) c) M u c k

theorem optimal_gram_gain (p H B T M u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (size : Γ ⊢[PRAAx] le (u+c) M)
    (rank : Γ ⊢[PRAAx] hasFullColRank p T M (u+c))
    (metric : Γ ⊢[PRAAx] nonzero (determinant H (u+c)))
    (basis : Γ ⊢[PRAAx] nonzero (determinant B (u+c))) :
    let N := u+c
    let Y := subMat B zero zero N u
    let Z := subMat B zero u N c
    let gain := gramGain p T B M u c (bestShift p T B M u c)
    let d := kernelLoss p T B M u c
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) d ⋏
      ZT.eq (value p (determinant (gramMatrix H B N) N))
        (value p (determinant H N) + ZT.ofNat two*(gain+d)) ⋏
      zle (gramGain p T B M u c k) gain ⋏
      ZT.eq gain (rowLatticeVal p (quotientStackMat T Y Z M u c) (M+c) N - rowLatticeVal p T M N) := by
  intro N Y Z gain d
  have split := gram_value_eq_hcat_subMat p H B u c hp metric basis
  have defect := filtered_stack_defect_eq p T Y Z M u c hp size rank split.andE₁
  have best := filteredStackGain_stabilizes_at_exp p T Y Z M u c (bestShift p T B M u c)
    hp defect.andE₁ (zle_refl _)
  have quot := quotientStackMat_val_eq p T Y Z M u c hp size rank defect.andE₁
  have limit := filteredStackGain_le_stabilized p T Y Z M u c k hp defect.andE₁
  refine .andI defect.andE₂.andE₂.andE₁ (.andI ?_ (.andI
    (zle_congr rfl (ZT.toZ_eq best).symm limit)
    (ZT.derive ((ZT.toZ_eq best).trans (ZT.toZ_eq quot.andE₂).symm))))
  have sum : Γ ⊢[PRAAx] ZT.eq (value p (determinant B N)) (gain+d) := by
    refine ZT.derive ?_
    have hd : _ = ZT.toZ Γ d := ZT.toZ_eq defect.andE₂.andE₂.andE₂
    have hg : ZT.toZ Γ gain = _ := ZT.toZ_eq best
    rw [ZT.toZ_add,← hd,ZT.toZ_sub,ZT.toZ_eq split.andE₂.andE₂.andE₂.andE₁,hg]
    ring
  refine ZT.derive ?_
  rw [ZT.toZ_eq (gram_matrix_value p H B N hp metric basis).andE₂,
    ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq sum,← ZT.toZ_mul,← ZT.toZ_add]

#print axioms optimal_gram_gain

end LeanProofs.IPRA.Analysis.RationalGramDefect
