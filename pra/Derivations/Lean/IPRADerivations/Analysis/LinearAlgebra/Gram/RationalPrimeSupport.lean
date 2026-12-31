import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPrimeDivisorTest

/-! # Support of a generator with an integral complement

From AB = kI a prime ideal containing A can only lie over a
divisor of k. Otherwise B/k is a local right inverse, so the
ideal contains an integral representative of the unit. -/

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockSchur (subst_blk)
open RationalColumnDenominator (subst_patchQuotient)
open RationalCosetCode (latticeMem subst_latticeMem)
open RationalDivision (reciprocal)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralRepresentation (orderData subst_orderData primeIdealAbove subst_primeIdealAbove)
open RationalLocalQuotient (quotient quotient_of_multiple recover)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_mul_left wellFormedRect_scaleMat)
open RationalMatrixValuation
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algCoords subst_algCoords inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h D p k A B K : PTm n}

theorem inverse_at_unit (hp : Γ ⊢[PRAAx] prime p) (nd : Γ ⊢[PRAAx] neg (dvd p k))
    (ab : Γ ⊢[PRAAx] pair A B h k) :
    Γ ⊢[PRAAx] integralRect p (quotient k B h) h h ⋏
      matEq (matMul A (quotient k B h) h h h) (identityMat h) h h := by
  have pos : Γ ⊢[PRAAx] le one k := OrderTactics.one_le_of_ne_zero
    (.impI (nd.wk.impE ((rem_of_eq .hyp0).eqTrans (rem_zero p))))
  have b := integral_of_integer hp ab.andE₂.andE₁
  have small := unscale hp (natural_unit hp pos nd)
    (of_equal hp (recover k B h pos) (of_integral hp b))
  exact .andI (integral_of_bound hp (wellFormedRect_scaleMat _ _ _ _) small)
    (matEq_trans (scaleMat_mul_left (reciprocal (natCode k)) A B h h h)
      (quotient_of_multiple k _ _ _ pos (matEq_symm ab.andE₂.andE₂.andE₁)))

theorem prime_support (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (ab : Γ ⊢[PRAAx] pair A B h k) (ra : Γ ⊢[PRAAx] inRegAlg E a h A)
    (w : Γ ⊢[PRAAx] primeIdealAbove E a h p K) (mem : Γ ⊢[PRAAx] latticeMem K h (algCoords A a h)) :
    Γ ⊢[PRAAx] dvd p k := by
  ipra_cases eq_or_ne (rem k p) zero as [yes,no] with [hp,ord,ab,ra,w,mem]
  · exact yes
  have inv := inverse_at_unit hp no ab
  have u := ord.andE₂.andE₂.andE₁
  have v := integralRect_matMul _ _ _ _ _ _ hp inv.andE₁ (integral_of_integer hp u)
  have act := ipra_chain matEq_trans [matEq_symm (matMul_assoc A (quotient k B h) a h h h one),
    matMul_congr_left _ _ _ _ inv.andE₂, matMul_id_left _ _ _]
  have hit := ideal_residue_action hp ord w.andE₁ w.andE₂.andE₁ ra ab.andE₁ mem v u (eqAt hp act)
  exact .botE _ (w.andE₂.andE₂.andE₁.impE hit)

theorem idealEntries_of_support {X U V : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (ab : Γ ⊢[PRAAx] pair A B h k) (ra : Γ ⊢[PRAAx] inRegAlg E a h A)
    (inc : Γ ⊢[PRAAx] dvd p k ⟶ idealEntries p E a h A X U V) :
    Γ ⊢[PRAAx] idealEntries p E a h A X U V := by
  unfold idealEntries
  ipra_enter [hi,hj] with [hp,ord,ab,ra,inc] using
    [subst_prime,subst_orderData,subst_pair,subst_inRegAlg,subst_idealEntries,subst_idealEntry,subst_blk]
  unfold idealEntry
  ipra_enter [w,ak] with [hp,ord,ab,ra,inc,hi,hj] using [subst_prime,subst_orderData,subst_pair,
    subst_inRegAlg,subst_idealEntries,subst_primeIdealAbove,subst_latticeMem,subst_algCoords,
    subst_blk,subst_patchQuotient]
  have div := prime_support hp ord ab ra w ak
  exact idealEntry_at (idealEntries_at (inc.impE div) hi hj) w ak

#print axioms inverse_at_unit
#print axioms prime_support
#print axioms idealEntries_of_support

end LeanProofs.IPRA.Analysis.RationalNormRows
