import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProductDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowStabilizer

/-! # Reading norm divisibility from row stabilizers

At each of the two primes of norm pq, multiplication by the
complementary factor tests the entire difference from the identity.
For norm N only the final block of rows is tested. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMatrixValuation (leftDivides subst_leftDivides norm_divides_difference
  norm_product_difference fixesRows eqAt transAt)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q N A B h : PTm n}

def fullFactor (p A U h Z : PTm n) :=
  let m := U*h
  leftDivides p (blockMetric A U h) (matSub Z (identityMat m) m m) m m

def finalFactor (N A U h Z : PTm n) :=
  let m := U*h
  let R := lastBlock U h
  leftDivides N A (matSub (matMul R Z h m m) R h m) h m

ipra_subst fullFactor [subst_leftDivides,subst_blockMetric,subst_matSub,subst_identityMat]
ipra_subst finalFactor [subst_leftDivides,subst_matSub,subst_matMul,subst_lastBlock]

theorem full_factor (U Z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (nd : Γ ⊢[PRAAx] neg (dvd p q)) (f : Γ ⊢[PRAAx] pair A B h (p*q)) :
    Γ ⊢[PRAAx] Fm.iff (fixesRows p one (blockMetric B U h) (U*h) Z (U*h))
      (fullFactor p A U h Z) := by
  have d := (repeat_pair U f).andE₂.andE₂
  have e := matMul_id_right (Γ := Γ) (blockMetric B U h) (U*h) (U*h)
  exact Prf.iffTrans (.iffI (.impI (transAt hp.wk .hyp0 (eqAt hp.wk (matEq_symm e.wk))))
    (.impI (transAt hp.wk .hyp0 (eqAt hp.wk e.wk))))
    (norm_product_difference Z (identityMat (U*h)) (U*h) hp nd d.andE₁ d.andE₂)

theorem final_factor (U Z : PTm n) (hn : Γ ⊢[PRAAx] prime N) (f : Γ ⊢[PRAAx] pair A B h N) :
    Γ ⊢[PRAAx] Fm.iff (fixesRows N one (lastRows B U h) h Z (U*h))
      (finalFactor N A U h Z) := by
  have d := f.andE₂.andE₂
  have e := matMul_assoc (Γ := Γ) B (lastBlock U h) Z h h (U*h) (U*h)
  exact Prf.iffTrans (.iffI (.impI (transAt hn.wk (eqAt hn.wk (matEq_symm e.wk)) .hyp0))
    (.impI (transAt hn.wk (eqAt hn.wk e.wk) .hyp0)))
    (norm_divides_difference _ _ (U*h) hn d.andE₁ d.andE₂)

#print axioms full_factor
#print axioms final_factor

end LeanProofs.IPRA.Analysis.RationalNormRows
