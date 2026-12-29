import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceCodes

/-! # Deciding membership in a finite shear piece

Compile the frame test with the polynomial value as an input. This
keeps the bounded formula independent of the coefficient reader and
lets the test run on a representative of any scaled residue. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 33600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bit_cases bounded_reflection)
open RationalMatrixHorner (scalarHorner subst_scalarHorner)
open RationalSlicedFrame (formula_strongPlaneB formula_integralRectB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_bounded shearFibre (p a m b r B C D U W T A K) as shearFibreB formula_shearFibreB
  using [formula_strongPlaneB,formula_integralRectB]

def pieceCheck (p a m z W T A K j : PTm n) :=
  let k := a+one
  let b := shearCandidateWidth p a k m z
  lt j (size (pieceModulus p a) m m) ⋏ lt z (shearCandidateSize p a k m) ⋏
    shearChoice p a k A m ≐ z ⋏ shearFibre p a m b (monus m b)
      (shearCandidateB p a k m z) (shearCandidateC p a k m z)
      (shearCandidateD p a k m z) (shearCandidateU p a k m z) W T A K

ipra_subst pieceCheck [subst_size,subst_pieceModulus,subst_shearCandidateSize,subst_shearChoice,
  subst_shearFibre,subst_shearCandidateWidth,subst_shearCandidateB,subst_shearCandidateC,
  subst_shearCandidateD,subst_shearCandidateU,subst_ap2]

ipra_bounded pieceCheck (p a m z W T A K j) as pieceCheckB formula_pieceCheckB
  using [formula_shearFibreB]

private def classTest : BFm 9 :=
  pieceCheckB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)

def pieceCheckBit (p a m z W T A K j : PTm n) := bit classTest ![p,a,m,z,W,T,A,K,j]

ipra_subst pieceCheckBit [bit_subst]

def pieceBit (F : PTm 2) (p a m d y z W T j : PTm n) :=
  let K := pieceSample p a m z j
  pieceCheckBit p a m z W T (scalarHorner F K m d y (succ d)) K j

ipra_subst pieceBit [subst_pieceCheckBit,subst_pieceSample,subst_scalarHorner]

theorem pieceBit_cases (F : PTm 2) (p a m d y z W T j : PTm n) :
    Γ ⊢[PRAAx] Bit (pieceBit F p a m d y z W T j) := by
  let K := pieceSample p a m z j
  exact bit_cases classTest ![p,a,m,z,W,T,scalarHorner F K m d y (succ d),K,j]

theorem pieceBit_iff (F : PTm 2) (p a m d y z W T j : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (pieceBit F p a m d y z W T j ≐ one)
      (pieceClass F p a m d y z W T j) := by
  let K := pieceSample p a m z j
  have spec := bounded_reflection (Γ := Γ) classTest
    ![p,a,m,z,W,T,scalarHorner F K m d y (succ d),K,j]
  rw [classTest,formula_pieceCheckB,subst_pieceCheck] at spec
  exact spec

#print axioms formula_shearFibreB
#print axioms formula_pieceCheckB

#print axioms pieceBit_cases
#print axioms pieceBit_iff

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
