import IPRADerivations.Algebra.FiniteFields.Words.PrimarySeparation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimary

/-! # Pointwise disjointness of the primary weights

On the same group, any two different irreducible polynomials give
weights whose product vanishes at every index. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base)
open LeanProofs.IPRA.Algebra.FiniteFields
  (primarySupport primarySupport_cases primary_overlap primary_off)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d e H K a : PTm n}

theorem primary_absent (S : PTm n) (h : Γ ⊢[PRAAx] primarySupport p N N d H (packedWord p N a) ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq (primary.val a (inputs p N d S H)) (ZT.ofNat zero) :=
  ZT.derive ((ZT.toZ_eq (primary_at _ _ _ _ _ _)).trans (ZT.toZ_eq (primary_off h)))

theorem primary_excluded (S : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (k : Γ ⊢[PRAAx] valid p e K) (hn : Γ ⊢[PRAAx] le one N)
    (v : Γ ⊢[PRAAx] neg (d ≐ e ⋏ H ≐ K))
    (y : Γ ⊢[PRAAx] primarySupport p N N e K (packedWord p N a) ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (primary.val a (inputs p N d S H)) (ZT.ofNat zero) := by
  ipra_cases (primarySupport_cases p N N d H (packedWord p N a)) as [off,on] with [h,k,hn,v,y]
  · exact primary_absent _ off
  exact .botE _ (v.impE (primary_overlap h k hn (le_refl _) (le_refl _) (code_lt _ (base h) hn) on y))

theorem primary_disjoint (S T a : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (k : Γ ⊢[PRAAx] valid p e K) (hn : Γ ⊢[PRAAx] le one N)
    (v : Γ ⊢[PRAAx] neg (d ≐ e ⋏ H ≐ K)) :
    Γ ⊢[PRAAx] ZT.eq (primary.val a (inputs p N d S H)) (ZT.ofNat zero) ⋎
      ZT.eq (primary.val a (inputs p N e T K)) (ZT.ofNat zero) := by
  ipra_cases (primarySupport_cases p N N e K (packedWord p N a)) as [off,on] with [h,k,hn,v]
  · exact .orI₂ (primary_absent _ off)
  exact .orI₁ (primary_excluded _ h k hn v on)

#print axioms primary_disjoint

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
