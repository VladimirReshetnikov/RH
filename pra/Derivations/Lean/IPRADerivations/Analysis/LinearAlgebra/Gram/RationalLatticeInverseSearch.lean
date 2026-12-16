import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeModularInverse
import IPRADerivations.Foundations.BoundedSyntaxSearch

/-! # Find a modular inverse by bounded search over matrix keys -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalMatrixAlgebra
open RationalIntegralBlocks (integerRect integer_mul integer_identity)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q t k i j X : PTm n}

variable {Y Z a b c d G H U V J T h : PTm n}

open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalIntegralBlocks (subst_integerRect)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
variable {A B : PTm n}

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula leastAt leastAt_le leastAt_hit subst_pack)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)

def unitProductB (X Y M q : PTm n) : BFm n :=
  .eq (rectKey (matMul X Y q q q) q q M) (rectKey (identityMat q) q q M)

def twoSidedB (X Y M q : PTm n) : BFm n :=
  .and (unitProductB X Y M q) (unitProductB Y X M q)

private def inverseTest : BFm 4 :=
  twoSidedB (var 1) (readRect (var 2) (var 3) (var 3) (var 0)) (var 2) (var 3)

def inverseKey (X M q : PTm n) :=
  leastAt inverseTest (pw (pw M q) q) ![X,M,q]

def inverseCandidate (X M q : PTm n) := readRect M q q (inverseKey X M q)

theorem subst_inverseKey {r : ℕ} (σ : Fin n → PTm r) (X M q : PTm n) :
    Syn.subst σ (inverseKey X M q) = inverseKey (Syn.subst σ X) (Syn.subst σ M) (Syn.subst σ q) := by
  simp only [inverseKey,leastAt,wit,Search.mu,subst_ap2,subst_pack,pw]
  congr 2
  funext i
  fin_cases i <;> rfl

ipra_subst inverseCandidate [subst_readRect,subst_inverseKey]

private theorem check_at (X M q k : PTm n) :
    (formula inverseTest).subst (Fin.cons k ![X,M,q]) = twoSided X (readRect M q q k) M q := by
  change (twoSided _ _ _ _).subst _ = _
  rw [subst_twoSided,subst_readRect]
  rfl

theorem inverse_of_twoSided (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] integerMatrix X q) (y : Γ ⊢[PRAAx] integerMatrix Y q)
    (e : Γ ⊢[PRAAx] twoSided X Y M q) :
    Γ ⊢[PRAAx] twoSided X (inverseCandidate X M q) M q := by
  have found := twoSided_congr hm x y x (readRect_integer _ _ _ _) (.eqRefl _) (rectKey_readRect Y q q hm) e
  rw [← check_at] at found
  have bound := lt_of_le_of_lt (leastAt_le inverseTest (pw (pw M q) q) ![X,M,q] found) (rectKey_lt Y q q hm)
  have ok := leastAt_hit inverseTest _ ![X,M,q] bound
  rw [check_at] at ok
  exact ok

#print axioms inverse_of_twoSided

end LeanProofs.IPRA.Analysis.RationalLatticeBox
