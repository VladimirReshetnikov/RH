import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedBit

/-! # A row index for listed units

The row lookup chooses one representative even for repeated signatures.
The index L is reserved for all matrices rejected by the filter. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (right_of_band)
open LeanProofs.IPRA.Foundations.BoundedFormulas (and_both)
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (lookup subst_lookup contains_cases
  contains_of_hit contains_spec)
open RationalMatrixAlgebra (condVal subst_condVal condVal_one condVal_zero)
open RationalMatrixValuation (traceSignature subst_traceSignature)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G : PTm 2} {p a m h L z X i : PTm n}

def signatureIndex (G : PTm 2) (p a m h L z X : PTm n) :=
  condVal (listedBit G p a m h L z X)
    (lookup (highKey G) L z (traceSignature p (signatureDepth a m h) m (m+a) X)) L

ipra_subst signatureIndex [subst_condVal,subst_listedBit,subst_lookup,subst_traceSignature,
  subst_signatureDepth]

theorem signatureIndex.hit (on : Γ ⊢[PRAAx] listedBit G p a m h L z X ≐ one) :
    Γ ⊢[PRAAx] lt (signatureIndex G p a m h L z X) L := by
  have found := right_of_band (contains_cases (highKey G) L z
    (traceSignature p (signatureDepth a m h) m (m+a) X)) on
  unfold signatureIndex
  exact lt_congr (condVal_one on).eqSymm (.eqRefl L) (contains_spec found).andE₁

theorem signatureIndex.miss (off : Γ ⊢[PRAAx] listedBit G p a m h L z X ≐ zero) :
    Γ ⊢[PRAAx] signatureIndex G p a m h L z X ≐ L :=
  condVal_zero off

theorem listedBit.of_match (hi : Γ ⊢[PRAAx] lt i L)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m X) ≐ one)
    (eq : Γ ⊢[PRAAx] traceSignature p (signatureDepth a m h) m (m+a) X ≐ inst2 (highKey G) i z) :
    Γ ⊢[PRAAx] listedBit G p a m h L z X ≐ one :=
  and_both (eqb_of_eq unit) (contains_of_hit hi eq.eqSymm)

#print axioms signatureIndex.hit
#print axioms signatureIndex.miss
#print axioms listedBit.of_match

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
