import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeySum

/-! # Reindexing a raw sum over the identity fibre

The index test now only sees the variable matrix Z. The coset
representative X appears in the weight at XZ. The inverse L is
used for the permutation proof and drops out of each summand. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 21100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalArithmetic (select subst_select)
open RationalFiberSum (translatedTerms translatedTerms_at translated_sum)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t W : PTm 2} {p a m h z w X L : PTm n}

def identityTerms (t W : PTm 2) : PTm 2 := translatedTerms t (rawWeight W) (leftPerm false)

def identityArgs (t : PTm 2) (p a m h z w X L : PTm n) :=
  let q := pw p (signatureDepth a m h)
  let v := keyArgs p a m h z zero zero zero w
  pairT v (pairT (leftData q m m X L) (inst2 t (unit q m) v))

ipra_subst identityArgs [subst_pairT,subst_leftData,subst_inst2,subst_keyArgs,subst_unit,
  subst_signatureDepth,subst_ap2]

theorem identityTerms_at (t W : PTm 2) (p a m h z w X L Z : PTm n) :
    let q := pw p (signatureDepth a m h)
    let v := keyArgs p a m h z zero zero zero w
    Γ ⊢[PRAAx] inst2 (identityTerms t W) Z (identityArgs t p a m h z w X L) ≐
      select (eqb (inst2 t Z v) (inst2 t (unit q m) v)) scalarZero (inst2 W (mul q m m m X Z) w) := by
  dsimp only [identityTerms,identityArgs]
  refine (translatedTerms_at _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [leftPerm_at,rawWeight_at] using [subst_select,subst_inst2]

theorem carriesIndex.sum (W : PTm 2)
    (hq : Γ ⊢[PRAAx] le two (pw p (signatureDepth a m h)))
    (bx : Γ ⊢[PRAAx] basisChange (pw p (signatureDepth a m h)) m X L)
    (act : Γ ⊢[PRAAx] carriesIndex t (pw p (signatureDepth a m h)) m X L
      (keyArgs p a m h z zero zero zero w)) :
    Γ ⊢[PRAAx] keySum t W p a m h z w (inst2 t X (keyArgs p a m h z zero zero zero w)) ≐
      sum (identityTerms t W) (keyCount p a m h) (identityArgs t p a m h z w X L) :=
  translated_sum (rawWeight W) (left_permutation m hq (basisChange_reverse hq bx) bx.andE₂.andE₂) act

#print axioms identityTerms_at
#print axioms carriesIndex.sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
