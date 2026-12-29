import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranslatedMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceDifferenceSums

/-! # Signed weights on the two identity fibers

Translation uses a packed product, so every row reads a valid weight
even if the translating matrix is singular. The frame tags ignore the
parameter used to read that weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalArithmetic (select subst_select select_one select_zero)
open RationalDivision (subst_subtract subtract_congr subtract_self rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAverages

variable {n : ℕ} {Γ : List (Fm PTm n)} {W P Q : PTm 2} {p a m h w x y : PTm n}

private theorem select_difference (u v : PTm n) (row : Γ ⊢[PRAAx] rationalEq w (RationalDivision.subtract x y)) :
    Γ ⊢[PRAAx] rationalEq (select (eqb u v) scalarZero w)
      (RationalDivision.subtract (select (eqb u v) scalarZero x) (select (eqb u v) scalarZero y)) := by
  ipra_cases (eq_or_ne u v) as [hit,miss] with [row]
  · have on := eqb_of_eq hit
    exact rationalEq_congr (select_one _ _ _ on).eqSymm
      (subtract_congr (select_one _ _ _ on).eqSymm (select_one _ _ _ on).eqSymm) row
  · have off := eqb_of_ne miss
    exact rationalEq_of_eq (ipra_chain [select_zero _ _ _ off, ← subtract_self scalarZero,
      ← subtract_congr (select_zero _ _ _ off) (select_zero _ _ _ off)])

private theorem select_test {u u' v v' : PTm n}
    (a : Γ ⊢[PRAAx] u ≐ u') (b : Γ ⊢[PRAAx] v ≐ v') (r : PTm n) :
    Γ ⊢[PRAAx] select (eqb u v) scalarZero r ≐ select (eqb u' v') scalarZero r := by
  ipra_rw [a,b] using [subst_select,subst_eqb]

private theorem identityMass_subtract (t : PTm 2) (z X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (diff : Γ ⊢[PRAAx] traceDifferenceWeights W P Q (keyCount p a m h) w x y)
    (tag : ∀ {s : ℕ} {Δ : List (Fm PTm s)} (p a m h z u v i : PTm s),
      Δ ⊢[PRAAx] inst2 t i (keyArgs p a m h z zero zero zero u) ≐
        inst2 t i (keyArgs p a m h z zero zero zero v)) :
    Γ ⊢[PRAAx] identityMass t W p a m h z w X ≐
      RationalDivision.subtract (identityMass t P p a m h z x X) (identityMass t Q p a m h z y X) := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (signatureDepth a m h)
  unfold identityMass
  refine traceDifferenceWeights.sum_eq ?_
  unfold traceDifferenceWeights
  ipra_enter [_hi] with [diff,hq] using [subst_traceDifferenceWeights,subst_rationalEq,
    RationalDivision.subst_subtract,subst_inst2,subst_keyCount,subst_identityArgs,subst_frameInverse,
    subst_ap2,subst_signatureDepth]
  ipra_scope i _ _ shifting [p,a,m,h,z,w,x,y,X]
  let e := unit (pw p' (signatureDepth a' m' h')) m'
  let L := frameInverse (pw p' (signatureDepth a' m' h')) m' m' X'
  refine rationalEq_congr (identityTerms_at t W p' a' m' h' z' w' X' L i).eqSymm
    (subtract_congr (identityTerms_at t P p' a' m' h' z' x' X' L i).eqSymm
      (identityTerms_at t Q p' a' m' h' z' y' X' L i).eqSymm) ?_
  refine rationalEq_congr (.eqRefl _)
    (subtract_congr (select_test (tag p' a' m' h' z' w' x' i) (tag p' a' m' h' z' w' x' e) _)
      (select_test (tag p' a' m' h' z' w' y' i) (tag p' a' m' h' z' w' y' e) _)) ?_
  exact select_difference _ _ (traceDifferenceWeights.atIndex diff (mul_lt m' m' m' X' i hq))

theorem sourceMass_subtract (z X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (diff : Γ ⊢[PRAAx] traceDifferenceWeights W P Q (keyCount p a m h) w x y) :
    Γ ⊢[PRAAx] identityMass sourceTag W p a m h z w X ≐
      RationalDivision.subtract (identityMass sourceTag P p a m h z x X) (identityMass sourceTag Q p a m h z y X) := by
  refine identityMass_subtract sourceTag z X hp diff ?_
  intro s Δ p a m h z u v i
  exact (sourceTag_at p a m h z zero zero zero u i).eqTrans
    (sourceTag_at p a m h z zero zero zero v i).eqSymm

theorem targetMass_subtract (z X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (diff : Γ ⊢[PRAAx] traceDifferenceWeights W P Q (keyCount p a m h) w x y) :
    Γ ⊢[PRAAx] identityMass targetTag W p a m h z w X ≐
      RationalDivision.subtract (identityMass targetTag P p a m h z x X) (identityMass targetTag Q p a m h z y X) := by
  refine identityMass_subtract targetTag z X hp diff ?_
  intro s Δ p a m h z u v i
  exact (targetTag_at p a m h z zero zero zero u i).eqTrans
    (targetTag_at p a m h z zero zero zero v i).eqSymm

#print axioms sourceMass_subtract
#print axioms targetMass_subtract

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
