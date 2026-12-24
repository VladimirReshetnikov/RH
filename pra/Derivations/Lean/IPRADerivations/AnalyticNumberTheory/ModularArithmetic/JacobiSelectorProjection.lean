import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueProjector
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiRowSeparation

/-! # Each place selector is idempotent modulo the split prime

The scalar on a unit row is zero at the chosen place and one
elsewhere. Zero rows at nonunit indices impose no condition. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt actsLeft_selector rowSelector_integer)
open RationalResidueProjector (projects projects_of_rows binaryRow subst_binaryRow)
open RationalLevelPrefix (subst_nextRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T m i H R u L : PTm n}

theorem selector_binary (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hi : Γ ⊢[PRAAx] lt i M) (hu : Γ ⊢[PRAAx] lt u M)
    (ht : Γ ⊢[PRAAx] integerRect T m m) (slot : Γ ⊢[PRAAx] splitRow q h M T m L u) :
    Γ ⊢[PRAAx] binaryRow q (placeSelector q h T m i) L m := by
  ipra_cases eq_or_ne (gcd u M) one as [unit,off] with [hq,hh,level,hi,hu,ht,slot]
  · have data := slot.andE₁.impE unit
    refine .orI₂ (.andI data.andE₁ ?_)
    ipra_cases eq_or_ne u i as [same,ne] with [hq,hh,level,hi,hu,ht,data]
    · refine .orI₁ (actsLeft_selector hq ht data.andE₁ data.andE₂ ?_)
      ipra_rw [same] using [pw,rem]
      exact selector_zero _ hq
    · exact .orI₂ (actsLeft_selector hq ht data.andE₁ data.andE₂
        (selector_one hq hh level hu hi ne))
  · exact .orI₁ (slot.andE₂.impE off)

theorem selector_projects (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hi : Γ ⊢[PRAAx] lt i M) (ht : Γ ⊢[PRAAx] integerRect T m m)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (ir : Γ ⊢[PRAAx] integralRect q R m M)
    (inv : Γ ⊢[PRAAx] modAt q one (matMul R H m M m) (identityMat m) m m) :
    Γ ⊢[PRAAx] projects q (placeSelector q h T m i) m := by
  refine projects_of_rows hq (rowSelector_integer q (pw (primitiveSeed q) (h*i)) ht) ir inv ?_
  ipra_enter [hu] with [hq,hh,level,hi,ht] using [Fermat.subst_prime,subst_integerRect,
    subst_binaryRow,subst_nextRow,RationalMatrixValuation.subst_rowSelector,pw,subst_primitiveSeed]
  exact selector_binary hq hh level hi hu ht (rows.allOpen.wk.impE hu)

#print axioms selector_binary
#print axioms selector_projects

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
