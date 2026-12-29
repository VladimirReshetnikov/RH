import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnUnitSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMassRecord

/-! # Scalar records from class functions on packed units

Supply an unnormalized function on the packed matrices. Its values
on nonunits are ignored. A valid record only needs cyclic symmetry
on pairs of units and integral polynomial coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open PackedRectangle (centralUnits conjugateUnits centralUnits_of_conjugateUnits
  pieceModulus pieceModulus_ge_two subst_pieceModulus pointWeights pointData subst_pointData)
open Primes (prime)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalMatrixHorner (coefficientsIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F D : PTm 2} {p a m d y x : PTm n}

def unitRecord (p a m d y z W T x C : PTm n) :=
  massRecord a d y z W T (densityArgs (pieceModulus p a) m x) C

def unitPiece (F D : PTm 2) (p a m d y z W T X x : PTm n) :=
  unitSum (pointWeights F) D (pieceModulus p a) m x (pointData p a m d y z W T X)

ipra_subst unitRecord [subst_massRecord,subst_densityArgs,subst_pieceModulus]
ipra_subst unitPiece [subst_unitSum,subst_pieceModulus,subst_pointData]

theorem unitRecord_valid (z W T C : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] centralUnits D (pieceModulus p a) m x) :
    Γ ⊢[PRAAx] massValid F (unitDensity D) p m (unitRecord p a m d y z W T x C) :=
  massValid_record z W T C hi (unitDensity_central (pieceModulus_ge_two a hp) hm h)

theorem unitRecord_of_conjugate (z W T C : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] conjugateUnits D (pieceModulus p a) m x) :
    Γ ⊢[PRAAx] massValid F (unitDensity D) p m (unitRecord p a m d y z W T x C) :=
  unitRecord_valid z W T C hp hm hi (centralUnits_of_conjugateUnits (pieceModulus_ge_two a hp) h)

theorem massPoint_record (F c : PTm 2) (p a m d y z W T X x C : PTm n) :
    Γ ⊢[PRAAx] massPoint F c p m X (massRecord a d y z W T x C) ≐
      multiply C (pieceMass F c p a m d y z W T X x) := by
  dsimp only [massPoint,massRecord]
  ipra_rw* [fst_pair,snd_pair] using [subst_multiply,subst_pieceMass,subst_fstT,subst_sndT]

theorem unitRecord_point (F D : PTm 2) (a d y z W T X x C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] massPoint F (unitDensity D) p m X (unitRecord p a m d y z W T x C) ≐
      multiply C (unitPiece F D p a m d y z W T X x) :=
  (massPoint_record _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (multiply_congr (.eqRefl _)
    (massSum_density (pointWeights F) D x (pointData p a m d y z W T X) (pieceModulus_ge_two a hp) hm))

#print axioms unitRecord_valid
#print axioms unitRecord_of_conjugate
#print axioms massPoint_record
#print axioms unitRecord_point

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
