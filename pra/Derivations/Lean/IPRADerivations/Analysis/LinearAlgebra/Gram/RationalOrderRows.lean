import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularChange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularDivisor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularRows

/-! # Quotients of local changes in the regular representation

The local divisibility tests allow an arbitrary integral matrix as
quotient. For isometric points every such quotient is itself a
matrix over the represented algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDoubleCoset (changeAt subst_changeAt isometricPoint sends change_regular)
open RationalMatrixAlgebra (identityMat subst_identityMat matMul subst_matMul)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric isCommRatAlg inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderRows (L : PTm 2) (E a p q N U h A C d γ t u : PTm n) :=
  let m := U*h
  let z := fun l => changeAt L l m d γ t u
  let full := fun l => regularDivides E a l (blockMetric A U h)
    (matSub (z l) (identityMat m) m m) m m U U h
  let R := lastBlock U h
  full p ⋏ full q ⋏
    regularDivides E a N C (matSub (matMul R (z N) h m m) R h m) h m one U h

ipra_subst orderRows [subst_regularDivides,subst_blockMetric,subst_changeAt,subst_matSub,
  subst_identityMat,subst_matMul,subst_lastBlock]

theorem order_rows {L : PTm 2} {E a H U h p q N A B C D d γ t u : PTm n}
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (hu : Γ ⊢[PRAAx] le one U)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q)) (cd : Γ ⊢[PRAAx] pair C D h N)
    (rb : Γ ⊢[PRAAx] inRegAlg E a h B) (rd : Γ ⊢[PRAAx] inRegAlg E a h D)
    (l : Γ ⊢[PRAAx] isometricPoint L E a H U h d t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a H U h d u)
    (f : Γ ⊢[PRAAx] sends L E a H U h d zero γ t u) :
    Γ ⊢[PRAAx] Fm.iff (factorRows L p q N U h A C d γ t u)
      (orderRows L E a p q N U h A C d γ t u) := by
  have ba := (repeat_pair U ab).andE₂.andE₂.andE₂
  have b := regular_factors U rb rd
  have pos := Common.one_le_mul p q (le_trans Common.one_le_two hp.andE₁)
    (le_trans Common.one_le_two hq.andE₁)
  have rp := regular_rows alg.andE₁ hu (change_regular hp alg l r f)
  have rq := regular_rows alg.andE₁ hu (change_regular hq alg l r f)
  have rn := regular_rows alg.andE₁ hu (change_regular hn alg l r f)
  exact .iffAnd (regular_divides p alg.andE₁ (.eqRefl _) (.eqRefl _) pos ba b.andE₁ rp.andE₁)
    (.iffAnd (regular_divides q alg.andE₁ (.eqRefl _) (.eqRefl _) pos ba b.andE₁ rq.andE₁)
      (regular_divides N alg.andE₁ (one_mul h).eqSymm (.eqRefl _)
        (le_trans Common.one_le_two hn.andE₁) cd.andE₂.andE₂.andE₂ b.andE₂ rn.andE₂))

#print axioms subst_orderRows
#print axioms order_rows

end LeanProofs.IPRA.Analysis.RationalNormRows
