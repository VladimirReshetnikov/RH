import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeIdealEntries
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProductDivisibility

/-! # Divisibility by a norm factor via prime ideals

For AB = BA = pqI with q a unit at p, the conditions at all
prime ideals over p containing A are exactly divisibility by A on
each component of the free module. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockRank (blockMetric_one)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralRepresentation (orderData)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalStarAlgebraTraceForm (inRegAlg blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q E a h D A B X U V : PTm n}

theorem norm_product_bound (hp : Γ ⊢[PRAAx] prime p) (unit : Γ ⊢[PRAAx] neg (dvd p q))
    (ab : Γ ⊢[PRAAx] pair A B h (p*q)) :
    Γ ⊢[PRAAx] bound p (matMul A B h h h) h h (ZT.ofNat one) := by
  refine (norm_product_divides B h hp unit ab.andE₂.andE₂.andE₂ ab.andE₂.andE₂.andE₁).iffMpr ?_
  unfold leftDivides
  ipra_witness (identityMat h) using [subst_integralRect,subst_matMul,subst_matEq]
  exact .andI (integralRect_identityMat _ _ hp) (matEq_symm (matMul_id_right _ _ _))

theorem prime_kernel_test (hp : Γ ⊢[PRAAx] prime p) (unit : Γ ⊢[PRAAx] neg (dvd p q))
    (ord : Γ ⊢[PRAAx] orderData E a h D) (red : Γ ⊢[PRAAx] reducedAt p E h)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q))
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (rb : Γ ⊢[PRAAx] inRegAlg E a h B)
    (rx : Γ ⊢[PRAAx] isBlockAlgMat E a U V h X) (ix : Γ ⊢[PRAAx] integralRect p X (U*h) (V*h)) :
    Γ ⊢[PRAAx] Fm.iff (leftDivides p (blockMetric A U h) X (U*h) (V*h))
      (primeEntries p E a h A X U V) := by
  have r := (repeat_pair U ab).andE₂.andE₂
  have test := norm_product_divides X (V*h) hp unit r.andE₁ r.andE₂
  have m := norm_product_bound hp unit ab
  have ia := integral_of_integer hp ab.andE₁
  have ib := integral_of_integer hp ab.andE₂.andE₁
  refine Prf.iffTrans ?_ (prime_entries hp ord ra ab.andE₁ rx ix)
  refine .iffI (.impI (blockPrimes_of_divides hp.wk ord.andE₂.andE₂.andE₂.andE₂.wk .hyp0)) ?_
  ipra_enter [t] with [hp,ord,red,ra,rb,ia,ib,m,rx,ix,test]
  exact test.iffMp (prime_block_test hp ord red ra rb ia ib m rx ix t)

theorem prime_divisor_test (hp : Γ ⊢[PRAAx] prime p) (unit : Γ ⊢[PRAAx] neg (dvd p q))
    (ord : Γ ⊢[PRAAx] orderData E a h D) (red : Γ ⊢[PRAAx] reducedAt p E h)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q))
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (rb : Γ ⊢[PRAAx] inRegAlg E a h B)
    (rx : Γ ⊢[PRAAx] isBlockAlgMat E a U V h X) (ix : Γ ⊢[PRAAx] integralRect p X (U*h) (V*h)) :
    Γ ⊢[PRAAx] Fm.iff (leftDivides p (blockMetric A U h) X (U*h) (V*h))
      (idealEntries p E a h A X U V) := by
  have test := prime_kernel_test hp unit ord red ab ra rb rx ix
  have ia := ab.andE₁
  refine .iffI ?_ ?_
  · ipra_enter [d] with [hp,ord,ra,ia,ix]
    exact idealEntries_of_divides hp ord ra ia ix d
  · ipra_enter [t] with [hp,ord,test]
    exact test.iffMpr (primeEntries_of_ideals hp ord t)

theorem change_divisor {m : PTm n} (e : Γ ⊢[PRAAx] matEq A B h h) :
    Γ ⊢[PRAAx] Fm.iff (leftDivides p A X h m) (leftDivides p B X h m) := by
  have aux {Δ : List (Fm PTm n)} {C F : PTm n} (eq : Δ ⊢[PRAAx] matEq C F h h)
      (d : Δ ⊢[PRAAx] leftDivides p C X h m) :
      Δ ⊢[PRAAx] leftDivides p F X h m := by
    unfold leftDivides at d
    ipra_obtain ⟨iy,prod⟩ := d with [eq] using [subst_leftDivides,subst_integralRect,subst_matMul,subst_matEq]
    unfold leftDivides
    ipra_witness (var 0) using [subst_integralRect,subst_matMul,subst_matEq]
    exact .andI iy (matEq_trans prod (matMul_congr_left _ _ _ _ eq))
  exact .iffI (.impI (aux e.wk .hyp0)) (.impI (aux (matEq_symm e.wk) .hyp0))

theorem prime_row_test (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D) (red : Γ ⊢[PRAAx] reducedAt p E h)
    (ab : Γ ⊢[PRAAx] pair A B h p)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (rb : Γ ⊢[PRAAx] inRegAlg E a h B)
    (rx : Γ ⊢[PRAAx] isBlockAlgMat E a one V h X) (ix : Γ ⊢[PRAAx] integralRect p X h (V*h)) :
    Γ ⊢[PRAAx] Fm.iff (leftDivides p A X h (V*h)) (idealEntries p E a h A X one V) := by
  have mult : Γ ⊢[PRAAx] pair A B h (p*one) := by
    ipra_rw [(mul_comm p one).eqTrans (one_mul p)] using [subst_pair]
    exact ab
  have e : Γ ⊢[PRAAx] integralRect p X (one*h) (V*h) := by
    ipra_rw [one_mul h] using [subst_integralRect]
    exact ix
  have t := prime_divisor_test hp (RationalPrimeValuationOrder.not_dvd_one_of_prime hp)
    ord red mult ra rb rx e
  ipra_rw [one_mul h] at t using [subst_leftDivides,subst_idealEntries]
  exact (change_divisor (matEq_symm (blockMetric_one A h))).iffTrans t

#print axioms norm_product_bound
#print axioms prime_kernel_test
#print axioms prime_divisor_test
#print axioms change_divisor
#print axioms prime_row_test

end LeanProofs.IPRA.Analysis.RationalNormRows
