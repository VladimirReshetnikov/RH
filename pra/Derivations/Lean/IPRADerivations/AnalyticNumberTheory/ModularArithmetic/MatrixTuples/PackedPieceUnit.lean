import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceCodes
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScaledShear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChartCorrection

/-! # Units in a scaled shear piece

The inverse commutes with the polynomial in the original matrix.
It therefore satisfies the same corner bound and stays integral
in the scaled frame. An inverse modulo the prime already suffices,
since correction produces an exact integral inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixHorner (scalarHorner_intertwines)
open RationalMatrixValuation (modAt eqAt correctedInverse corrected_inverse)
open RationalSlicedFrame (plane frameScale_inverse inScaledFrame)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p k a m K R d y z W T : PTm n}

theorem unimodular_of_frameTest (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (h : Γ ⊢[PRAAx] frameTest (pw p k) m m (localPack p k m m K) ≐ one) :
    let q := pw p k
    let X := frameInverse q m m (localPack p k m m K)
    let Y := rationalLift q m m X
    Γ ⊢[PRAAx] unimodular p K (correctedInverse p K Y m m) m := by
  intro q X Y
  have iy := integral_rationalLift q m m X hp
  ipra_obtain ⟨hx,left⟩ := frameInverse_spec h
  have right := reverse_inverse (le_trans hp.andE₁ (le_base_pw hk)) (localPack_lt k m m K hp) left
  have e : Γ ⊢[PRAAx] modAt p k (matMul K Y m m m) (identityMat m) m m := by
    refine modAt_of_localPack_eq hp (integralRect_matMul _ _ _ _ _ _ hp ik iy)
      (integralRect_identityMat _ _ hp) ?_
    exact ipra_chain [localPack_mul k hp ik iy,
      mul_eq q m m m (.eqRefl _) (localPack_rationalLift_self hp hx),right,
      ← localPack_identity m hp hk]
  ipra_obtain ⟨ir,kr,rk,_⟩ := corrected_inverse hp hk iy e
  exact ipra_and [ik,ir,kr,rk]

private theorem scaled_left_inverse {A b r B C D U e i : PTm n}
    (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (rk : Γ ⊢[PRAAx] matEq (matMul R K m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (inScaledFrame p a B C D U m b r R)
      (inScaledFrame p a B C D U m b r K) m m m) (identityMat m) m m := by
  ipra_obtain ⟨pr,rp⟩ := frameScale_inverse a hp f
  dsimp only [inScaledFrame]
  ipra_mat_mul [pr,rk,rp]

theorem shearPiece.unit (hp : Γ ⊢[PRAAx] prime p) (hu : Γ ⊢[PRAAx] unimodular p K R m)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K) :
    Γ ⊢[PRAAx] frameTest (pieceModulus p a) m m (pieceCode p a m z K) ≐ one := by
  ipra_obtain ⟨_,ir,kr,rk⟩ := hu
  have f := h.andE₂.andE₂
  dsimp only [inFrame,polynomialFibre] at f
  have c := scalarHorner_intertwines F y (le_refl (succ d)) (matEq_trans kr (matEq_symm rk))
  have g := shearFibre.of_commuting hp f.andE₁ ir (eqAt hp c)
  have hk := le_trans (pieceDepth_pos (Γ := Γ) a) (le_add_left _ a)
  have e := scaled_left_inverse a hp f.andE₁.andE₁ rk
  exact frameTest_of (localPack_lt _ _ _ _ hp) (localPack_section hp hk
    (shearFibre.scaled_integral hp g) (shearFibre.scaled_integral hp f) (eqAt hp e))

theorem shearPiece.unit_of_residue (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m K) ≐ one)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K) :
    Γ ⊢[PRAAx] frameTest (pieceModulus p a) m m (pieceCode p a m z K) ≐ one := by
  have ik := h.andE₂.andE₂.andE₂.andE₁
  have t : Γ ⊢[PRAAx] frameTest (pw p one) m m (localPack p one m m K) ≐ one := by
    ipra_rw [pw_one p] using [subst_frameTest]
    exact u
  exact shearPiece.unit hp (unimodular_of_frameTest hp (le_refl one) ik t) h

#print axioms unimodular_of_frameTest
#print axioms shearPiece.unit
#print axioms shearPiece.unit_of_residue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
