import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignatureWeight
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnUnitRecord

/-! # Unit records restricted to one power trace signature

The record reads the first m+a power traces at the precision of the
piece. Each qualifying packed unit keeps its original weight. All
other codes contribute zero, including singular codes with the
chosen signature. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.Analysis
open PackedRectangle (centralUnits frameTest_cases liftedSignature pieceDepth pieceModulus
  signatureArgs signatureWeight signatureWeight_central signatureWeight_hit signatureWeight_miss
  subst_pieceDepth subst_signatureArgs)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra (condVal condVal_congr condVal_zero condVal_one)
open RationalMatrixHorner (coefficientsIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F D : PTm 2}
  {p a m d y x k s N b X : PTm n}

def signatureRecord (p a m d y z W T b x C : PTm n) :=
  unitRecord p a m d y z W T (signatureArgs p (a+pieceDepth a) (pieceDepth a) m (m+a) b x) C

ipra_subst signatureRecord [subst_unitRecord,subst_signatureArgs,subst_pieceDepth,subst_ap2]

theorem signatureRecord_valid (z W T b C : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] centralUnits D (pieceModulus p a) m x) :
    Γ ⊢[PRAAx] massValid F (unitDensity (signatureWeight D)) p m
      (signatureRecord p a m d y z W T b x C) :=
  unitRecord_valid (a := a) z W T C hp hm hi
    (signatureWeight_central (m+a) b hp (le_add_left (pieceDepth a) a) h)

theorem signatureRecord_point (F D : PTm 2) (a d y z W T X b x C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] massPoint F (unitDensity (signatureWeight D)) p m X
        (signatureRecord p a m d y z W T b x C) ≐
      multiply C (unitPiece F (signatureWeight D) p a m d y z W T X
        (signatureArgs p (a+pieceDepth a) (pieceDepth a) m (m+a) b x)) :=
  unitRecord_point F (signatureWeight D) a d y z W T X
    (signatureArgs p (a+pieceDepth a) (pieceDepth a) m (m+a) b x) C hp hm

theorem unitValue_signature_hit (D : PTm 2) (q x : PTm n)
    (h : Γ ⊢[PRAAx] liftedSignature p k s m N X ≐ b) :
    Γ ⊢[PRAAx] unitValue (signatureWeight D) q m (signatureArgs p k s m N b x) X ≐
      unitValue D q m x X :=
  condVal_congr (.eqRefl _) (signatureWeight_hit D x h) (.eqRefl _)

theorem unitValue_signature_miss (D : PTm 2) (q x : PTm n)
    (h : Γ ⊢[PRAAx] neg (liftedSignature p k s m N X ≐ b)) :
    Γ ⊢[PRAAx] unitValue (signatureWeight D) q m (signatureArgs p k s m N b x) X ≐ scalarZero := by
  unfold unitValue
  ipra_cases (frameTest_cases q m m X) as [bad,good] with [h]
  · exact condVal_zero bad
  exact (condVal_one good).eqTrans (signatureWeight_miss D x h)

theorem unitValue_signature (D : PTm 2) (q p k s m N b x X : PTm n) :
    Γ ⊢[PRAAx] unitValue (signatureWeight D) q m (signatureArgs p k s m N b x) X ≐
      condVal (eqb (liftedSignature p k s m N X) b) (unitValue D q m x X) scalarZero := by
  ipra_cases (eq_or_ne (liftedSignature p k s m N X) b) as [hit,miss]
  · exact (unitValue_signature_hit D q x hit).eqTrans (condVal_one (eqb_of_eq hit)).eqSymm
  exact (unitValue_signature_miss D q x miss).eqTrans (condVal_zero (eqb_of_ne miss)).eqSymm

#print axioms signatureRecord_valid
#print axioms signatureRecord_point
#print axioms unitValue_signature_hit
#print axioms unitValue_signature_miss
#print axioms unitValue_signature

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
