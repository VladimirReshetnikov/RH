import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegralResidue
import IPRADerivations.Foundations.SignedRowDivisibility

/-! # Comparing signed division with reduction of scalar codes

Both programs return the same digit modulo every positive D.
The identity works for any presentation of a signed integer as a
difference of natural numbers, including when the difference is negative. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianSignedDivisibility

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder same_residue remainder_nat)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open GaussianSignedScalar (signed signed_canonical)
open SpreadNeighborIntegral (integer)
open SpreadNeighborScalar (residue)
open SpreadNeighborIntegralResidue (holds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q D : PTm n}

theorem signed_digit (z : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] remainder z D ≐ rem (z.pos + pred D*z.neg) D := by
  obtain ⟨a,b⟩ := z
  refine (same_residue D ⟨a,b⟩ (ZT.ofNat (a + pred D*b)) (-ZT.ofNat b) hD ?_).eqTrans
    (remainder_nat D _ hD)
  ipra_lc natEq (congrMul (Common.pos_of_one_le hD) (.eqRefl b))

theorem remainder_of_code (z : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] q ≐ signed z.pos z.neg) :
    Γ ⊢[PRAAx] integer q ⋏ (rem (residue q D) D ≐ remainder z D) :=
  let h := SpreadNeighborIntegralResidue.read hD
    ((recode_congr e).eqTrans (recode_eq _ (signed_canonical _ _)))
  .andI h.andE₁ (h.andE₂.eqTrans (signed_digit z hD).eqSymm)

theorem holds_of_zero (z : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] q ≐ signed z.pos z.neg) (h : Γ ⊢[PRAAx] remainder z D ≐ zero) :
    Γ ⊢[PRAAx] holds q D zero :=
  let digit := remainder_of_code z hD e
  .andI digit.andE₁ (digit.andE₂.eqTrans (h.eqTrans (rem_zero D).eqSymm))

theorem zero_of_holds (z : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] q ≐ signed z.pos z.neg) (h : Γ ⊢[PRAAx] holds q D zero) :
    Γ ⊢[PRAAx] remainder z D ≐ zero :=
  (remainder_of_code z hD e).andE₂.eqSymm.eqTrans (h.andE₂.eqTrans (rem_zero D))

def allZero (b : ZB) (N x D : PTm n) :=
  let z := b.val (var 0) (Syn.shift x)
  Fm.all (lt (var 0) (Syn.shift N) ⟶ holds (signed z.pos z.neg) (Syn.shift D) zero)

theorem allZero_of_testDiv (b : ZB) (N x D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le one (ZB.testDiv b N x D)) :
    Γ ⊢[PRAAx] allZero b N x D := by
  unfold allZero
  ipra_enter [hi] with [hD,h] using [ZB.subst_testDiv]
  exact holds_of_zero (b.val (var 0) _) hD (.eqRefl _) (ZB.divides_at b _ _ _ _ h hi)

theorem testDiv_of_allZero (b : ZB) (N x D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] allZero b N x D) :
    Γ ⊢[PRAAx] le one (ZB.testDiv b N x D) := by
  refine ZB.testDiv_of_all b N x D ?_
  unfold allZero at h
  ipra_enter [_hi] with [hD]
  exact zero_of_holds (b.val (var 0) _) hD (.eqRefl _) h.allImpOpen

theorem testDiv_iff (b : ZB) (N x D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] Fm.iff (le one (ZB.testDiv b N x D)) (allZero b N x D) :=
  .andI (.impI (allZero_of_testDiv b N x D hD.wk Prf.hyp0))
    (.impI (testDiv_of_allZero b N x D hD.wk Prf.hyp0))

theorem testDiv_iff_closed (b : ZB) :
    let N : PTm 3 := var 0
    let x : PTm 3 := var 1
    let D : PTm 3 := succ (var 2)
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (Fm.iff (le one (ZB.testDiv b N x D)) (allZero b N x D)) :=
  closeUniv 3 (testDiv_iff b _ _ _ (Common.one_le_succ _))

#print axioms signed_digit
#print axioms remainder_of_code
#print axioms holds_of_zero
#print axioms zero_of_holds
#print axioms testDiv_iff
#print axioms testDiv_iff_closed

end LeanProofs.IPRA.Analysis.GaussianSignedDivisibility
