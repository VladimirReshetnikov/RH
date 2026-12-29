import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeySelection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFactoredMask

/-! # The unit and signature tests as one bit

Matching frame indices preserve the filter independently of the
coefficient selected by that filter. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band band_bit)
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (contains contains_cases subst_contains)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra (condVal_band integralRect)
open RationalMatrixValuation (traceSignature subst_traceSignature)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m h z d y W T j X Y : PTm n}

def listedBit (G : PTm 2) (p a m h L z X : PTm n) :=
  let b := traceSignature p (signatureDepth a m h) m (m+a) X
  let unit := frameTest p m m (localPack p one m m X)
  band (eqb unit one) (contains (highKey G) L z b)

ipra_subst listedBit [band,subst_eqb,subst_frameTest,subst_localPack,subst_contains,
  subst_traceSignature,subst_signatureDepth]

theorem listedBit_cases (G : PTm 2) (p a m h L z X : PTm n) :
    Γ ⊢[PRAAx] Bit (listedBit G p a m h L z X) := by
  dsimp only [listedBit]
  exact band_bit (Common.eqb_zero_or_one _ _) (contains_cases (highKey G) L z _)

theorem listedValue_eq_select (G : PTm 2) (p a m h L z X D : PTm n) :
    Γ ⊢[PRAAx] listedValue G p a m h L z X D ≐
      RationalArithmetic.select (listedBit G p a m h L z X) scalarZero D := by
  dsimp only [listedValue,listedBit]
  exact condVal_band D _ (Common.eqb_zero_or_one _ _)

theorem pieceClass.listedBit_eq (G : PTm 2) (L u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (eq : let k := signatureDepth a m h
      Γ ⊢[PRAAx] pieceSource p a k m z X ≐ pieceTarget p a k m z Y) :
    Γ ⊢[PRAAx] listedBit G p a m h L u X ≐ listedBit G p a m h L u Y := by
  have x := c.andE₂.andE₂.andE₂.andE₁.andE₁
  have depth := le_trans (add_le_add_left a (pieceDepth_pos (Γ := Γ) a)) (signatureDepth_piece a m h)
  have unit := frameKeys_unit hp x ix iy depth eq
  have digits := (frameKeys_recover (m+a) hp x ix iy depth eq).andE₂.andE₂
  dsimp only [listedBit,band]
  ipra_rw [unit,digits] using [subst_eqb,subst_contains]

#print axioms listedBit_cases
#print axioms listedValue_eq_select
#print axioms pieceClass.listedBit_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
