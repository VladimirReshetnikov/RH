import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResidueRefinement
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedClassCancellation

/-! # The same expansion read by polynomial and by residue

An expansion has one local matrix and one signed weight per term.
Add the weights first by characteristic class or first by packed
residue. The resulting filtered totals agree exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalFiberSum (grouped total_of_selection subst_selectedTerm)
open RationalFiniteSum (sum maskedSum maskedTerms_at)
open RationalKernel (sum_eq)
open RationalArithmetic (subst_select)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K C R : PTm 2} {p m N M u : PTm n}

def codeWeights (K W : PTm 2) : PTm 2 := grouped (codeTag K) (tagWeight W)

def expansionArgs (p a m h L z N u w : PTm n) :=
  pairT N (pairT (filterArgs p a m h L z u) w)

ipra_subst expansionArgs [subst_pairT,subst_filterArgs]

theorem characteristicClasses.readClasses (G W : PTm 2) (a h L z w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (c : Γ ⊢[PRAAx] characteristicClasses K C R p m N M u) :
    let x := expansionArgs p a m h L z N u w
    Γ ⊢[PRAAx] sum (signatureSums G K W) L x ≐
      maskedSum (classWeights C W) (signatureMask G R) M x (filterArgs p a m h L z u) := by
  intro x
  refine Prf.eqTrans ?_ (signatureSums.total G R (classWeights C W) p a m h L z M u x)
  apply sum_eq
  dsimp only [x,expansionArgs]
  ipra_enter [_hi] with [hp,hm,c] using [Fermat.subst_prime,subst_characteristicClasses,
    subst_inst2,subst_filterArgs,subst_pairT]
  apply characteristicClasses.replace G _ hp hm c
  exact .allI (.impI (.eqRefl _))

theorem characteristicClasses.readCodes (G W : PTm 2) (a h L z w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] characteristicClasses K C R p m N M u) :
    let x := expansionArgs p a m h L z N u w
    Γ ⊢[PRAAx] sum (signatureSums G K W) L x ≐
      maskedSum (codeWeights K W) (signatureMask G deepLifts) (keyCount p a m h) x
        (filterArgs p a m h L z (listedLiftArgs p a m h)) := by
  intro x
  have rows : Γ ⊢[PRAAx] sum (signatureSums G K W) L x ≐
      sum (grouped (deepTag G) (codeWeights K W)) L (pairT (keyCount p a m h) x) := by
    apply sum_eq
    dsimp only [x,expansionArgs]
    ipra_enter [_hi] with [hp,c] using [Fermat.subst_prime,subst_characteristicClasses,
      subst_inst2,subst_filterArgs,subst_pairT,subst_keyCount]
    exact characteristicClasses.regroupCodes G W _ _ _ _ _ _ hp c
  refine rows.eqTrans (total_of_selection ?_)
  dsimp only [x,expansionArgs]
  ipra_enter [_hi] using [subst_selectedTerm,subst_pairT,subst_filterArgs,subst_inst2,subst_listedLiftArgs]
  ipra_rw [deepTag_at,maskedTerms_at,signatureMask_at] using [subst_selectedTerm,subst_select]
  exact signatureIndex.select _ _ _ _ _ _ _ _ _

theorem characteristicClasses.masked (G W : PTm 2) (a h L z w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (c : Γ ⊢[PRAAx] characteristicClasses K C R p m N M u) :
    let x := expansionArgs p a m h L z N u w
    Γ ⊢[PRAAx] maskedSum (classWeights C W) (signatureMask G R) M x (filterArgs p a m h L z u) ≐
      maskedSum (codeWeights K W) (signatureMask G deepLifts) (keyCount p a m h) x
        (filterArgs p a m h L z (listedLiftArgs p a m h)) :=
  (characteristicClasses.readClasses G W a h L z w hp hm c).eqSymm.eqTrans
    (characteristicClasses.readCodes G W a h L z w hp c)

#print axioms characteristicClasses.readClasses
#print axioms characteristicClasses.readCodes
#print axioms characteristicClasses.masked

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
