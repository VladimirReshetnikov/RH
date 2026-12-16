import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFeeGap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationModels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGramDefect

/-! # Minimum fee for a fixed choice of rows

Fix the metric and the whole basis, and allow a different rectangular
matrix of rows at each prime. Optimizing the shift and the carry leaves
exactly the loss on the auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open Primes (prime)
open TerminalOriginalPrimeExponent (SourceData)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix)
open RationalBlockMatrices (subMat)
open RationalLocalLattice (hasFullColRank filteredRowCost)
open RationalLocalOptimalCarry (filteredCarryCost)
open RationalGramDefect (bestShift kernelLoss gramGain optimal_gram_gain)
open PolynomialBisection (zle_congr zle_trans)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalRateAccount (prepend item)
open TerminalNewtonPrefix (subst_zle)

variable {Γ : List (Fm PTm 1)} {M : PRAModel} {x : M.V}

def menuFee (z : SourceData) (p H B T L h r c : PTm 1) (k : ZT 1) :=
  let u := h*r
  let m := u+c
  let Y := subMat B zero zero m u
  let Z := subMat B zero u m c
  let e := ZT.ofNat (filteredCarryCost p T Y Z L u c k)
  let t := filteredRowCost p T Z L m c
  stackFee (z.baseLogDen*z.baseLogDen) (fact z.far) h r z.lifts
    (inst2 (principal z) p (var 0)) (inst2 z.signed.neg p (var 0))
    k e t (value p (determinant H m))

theorem minimum_menu_fee (z : SourceData) (p H B T L h r c : PTm 1) (k : ZT 1)
    (hp : Γ ⊢[PRAAx] prime p)
    (size : Γ ⊢[PRAAx] le (h*r+c) L)
    (rank : Γ ⊢[PRAAx] hasFullColRank p T L (h*r+c))
    (metric : Γ ⊢[PRAAx] nonzero (determinant H (h*r+c)))
    (basis : Γ ⊢[PRAAx] nonzero (determinant B (h*r+c))) :
    let m := h*r+c
    let Q := determinant (gramMatrix H B m) m
    let K := bestShift p T B L (h*r) c
    let d := kernelLoss p T B L (h*r) c
    let W := two*(z.baseLogDen*z.baseLogDen)*fact z.far
    let price := menuFee z p H B T L h r c K
    Γ ⊢[PRAAx] zle (value p (determinant H m) + ZT.ofNat two*gramGain p T B L (h*r) c K)
        (value p Q) ⋏
      ZT.eq price ((valuationRow z Q h r).val p (var 0) + ZT.ofNat W*d) ⋏
      zle price (menuFee z p H B T L h r c k) := by
  intro m Q K d W price
  have opt := optimal_gram_gain p H B T L (h*r) c k hp size rank metric basis
  have gap := opt.andE₂.andE₁
  refine .andI (zle_congr rfl (ZT.toZ_eq gap).symm ?_) (.andI ?_ ?_)
  · ipra_zle 𝔞 two * zsl opt.andE₁
  · exact valuation_row_gap z Q h r p K _ _ _ d hp gap
  · exact stack_fee_antitone _ _ _ _ _ _ _ _ _ _ _ _ _ _ opt.andE₂.andE₂.andE₁

/-- The only local choices are the rectangular row matrix and its height.
The Smith calculation sets the shift, carry and row cost. -/
theorem local_stacks_of_menus (z : SourceData) (H B m h r c N : PTm 1) (U : ZB)
    (dim : (m ≐ h*r+c) ∈ theory M x)
    (metric : nonzero (determinant H m) ∈ theory M x)
    (basis : nonzero (determinant B m) ∈ theory M x)
    (rows : ∀ p : PTm 1, lt p N ∈ theory M x → prime p ∈ theory M x →
      ∃ T L : PTm 1, le (h*r+c) L ∈ theory M x ∧ hasFullColRank p T L (h*r+c) ∈ theory M x ∧
        zle (menuFee z p H B T L h r c (bestShift p T B L (h*r) c)) (U.val p (var 0)) ∈ theory M x) :
    localStacks z (determinant (gramMatrix H B m) m) h r N U (theory M x) := by
  intro p hi hp
  obtain ⟨T,L,size,rank,fee⟩ := rows p hi hp
  let u := h*r
  let n := u+c
  let K := bestShift p T B L u c
  let Y := subMat B zero zero n u
  let Z := subMat B zero u n c
  let e := ZT.ofNat (filteredCarryCost p T Y Z L u c K)
  let t := filteredRowCost p T Z L n c
  refine ⟨K,e,t,value p (determinant H n),?_,fee⟩
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend dim (prepend metric (prepend basis (prepend hp (prepend size (prepend rank nil)))))
  refine close (maximal M x) ctx ?_
  have eq : _ ⊢[PRAAx] m ≐ h*r+c := item ctx 0
  have hH : _ ⊢[PRAAx] nonzero (determinant H m) := item ctx 1
  have hB : _ ⊢[PRAAx] nonzero (determinant B m) := item ctx 2
  ipra_rw [eq] at hH using [subst_nonzero,subst_determinant]
  ipra_rw [eq] at hB using [subst_nonzero,subst_determinant]
  ipra_rw [eq] using [subst_zle,subst_value,subst_determinant,subst_gramMatrix]
  exact (minimum_menu_fee z p H B T L h r c K (item ctx 3) (item ctx 4) (item ctx 5) hH hB).andE₁

#print axioms minimum_menu_fee
#print axioms local_stacks_of_menus

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
