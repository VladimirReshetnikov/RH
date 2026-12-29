import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyMaps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLeftPermutation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberTranslation

/-! # Left multiplication transports the tests of a piece

A pair of invertible codes with a common index carries the two
identity tests to the tests of the chosen cell. We use the whole
space of square matrices as the domain of each permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 1570000
set_option maxRecDepth 26400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalFiberSum (transportsTest subst_transportsTest)
open RationalSlicedFrame (frameScale_integral frameScale_clear_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m h z d y S T j X Y L K : PTm n}

def carriesIndex (t : PTm 2) (q m X L v : PTm n) :=
  transportsTest t (leftPerm false) (size q m m) v (leftData q m m X L)
    (inst2 t X v) (inst2 t (unit q m) v)

ipra_subst carriesIndex [subst_transportsTest,subst_size,subst_leftData,subst_inst2,subst_unit]

theorem pieceClass.sourceTranslation (w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z S T j)
    (bx : Γ ⊢[PRAAx] basisChange (pw p (signatureDepth a m h)) m X L)
    (by' : Γ ⊢[PRAAx] basisChange (pw p (signatureDepth a m h)) m Y K)
    (eq : let k := signatureDepth a m h
      Γ ⊢[PRAAx] pieceSource p a k m z (keyMatrix p a m h X) ≐
        pieceTarget p a k m z (keyMatrix p a m h Y)) :
    Γ ⊢[PRAAx] carriesIndex sourceTag (pw p (signatureDepth a m h)) m X L
      (keyArgs p a m h z zero zero zero w) := by
  dsimp only at eq
  unfold carriesIndex transportsTest
  ipra_enter [hu] with [hp,c,bx,by',eq] using [Fermat.subst_prime,subst_pieceClass,subst_basisChange,
    subst_pieceSource,subst_pieceTarget,subst_keyMatrix,subst_signatureDepth,subst_size,subst_eqb,
    subst_inst2,subst_leftData,subst_unit,subst_keyArgs,subst_ap2]
  ipra_scope u _ _ shifting [a,m,h]
  have f := c.andE₂.andE₂.andE₂.andE₁.andE₁
  ipra_rw [leftPerm_at,sourceTag_at,sourceTag_at,sourceTag_at,sourceTag_at] using [subst_eqb,subst_inst2]
  exact forwardKey_translate hp (signatureDepth_pos a' m' h') (frameScale_integral a' hp f)
    (frameScale_clear_integral a' hp f) bx by' eq hu

theorem pieceClass.targetTranslation (w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z S T j)
    (bx : Γ ⊢[PRAAx] basisChange (pw p (signatureDepth a m h)) m X L)
    (by' : Γ ⊢[PRAAx] basisChange (pw p (signatureDepth a m h)) m Y K)
    (eq : let k := signatureDepth a m h
      Γ ⊢[PRAAx] pieceSource p a k m z (keyMatrix p a m h X) ≐
        pieceTarget p a k m z (keyMatrix p a m h Y)) :
    Γ ⊢[PRAAx] carriesIndex targetTag (pw p (signatureDepth a m h)) m Y K
      (keyArgs p a m h z zero zero zero w) := by
  dsimp only at eq
  unfold carriesIndex transportsTest
  ipra_enter [hu] with [hp,c,bx,by',eq] using [Fermat.subst_prime,subst_pieceClass,subst_basisChange,
    subst_pieceSource,subst_pieceTarget,subst_keyMatrix,subst_signatureDepth,subst_size,subst_eqb,
    subst_inst2,subst_leftData,subst_unit,subst_keyArgs,subst_ap2]
  ipra_scope u _ _ shifting [a,m,h]
  have f := c.andE₂.andE₂.andE₂.andE₁.andE₁
  ipra_rw [leftPerm_at,targetTag_at,targetTag_at,targetTag_at,targetTag_at] using [subst_eqb,subst_inst2]
  exact reverseKey_translate hp (signatureDepth_pos a' m' h') (frameScale_integral a' hp f)
    (frameScale_clear_integral a' hp f) bx by' eq hu

#print axioms pieceClass.sourceTranslation
#print axioms pieceClass.targetTranslation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
