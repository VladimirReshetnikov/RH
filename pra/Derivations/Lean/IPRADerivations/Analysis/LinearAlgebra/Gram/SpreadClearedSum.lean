import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Foundations.BoundedInductTactic

/-! Read a whole rational sum with nonnegative numerators at a
single denominator, including the zero-length sum. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClearedSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (scalar_congr scalar_add_same)
open RationalArithmetic (represents subst_represents)
open RationalGaussianEmbedding (scalar_zero_represents)
open GaussianRationalLinearProduct (scalar_zero_code)
open RationalFiniteSum (sum subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fold (f b : PTm 2) (x y D m : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      represents (inst2 f (var 0) (Syn.shift x)) (ZT.ofNat (inst2 b (var 0) (Syn.shift y))) (Syn.shift D))) :
    Γ ⊢[PRAAx] represents (sum f m x) (ZT.ofNat (ap2 (sumF b) m y)) D := by
  ipra_binduct_upto m using [subst_sum,subst_represents]
  · refine scalar_congr (scalar_zero_code.eqTrans (RationalFiniteSum.sum_zero _ _).eqSymm)
      ?_ (.eqRefl _) (scalar_zero_represents D)
    apply ZT.derive
    rw [ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (sum_zero b y)]
  · ipra_step [ih,hi] with [hD] using [subst_sum,subst_represents]
    refine scalar_congr (RationalFiniteSum.sum_succ _ _ _).eqSymm ?_ (.eqRefl _)
      (scalar_add_same _ _ _ _ _ hD ih (h.allOpen.wk2.impE hi))
    apply ZT.derive
    rw [ZT.toZ_add,ZT.toZ_ofNat,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (sum_succ' b _ _),
      Q.mk_add,map_add]
    rfl

#print axioms fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClearedSum
