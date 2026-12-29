import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCellSamples
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskedError
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel

/-! # The indicator of one scaled cell

A sample contributes its signed weight exactly when it preserves
the scaled lattice and acts by the requested code on the quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 20100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band band_bit band_iff)
open GaussianRationalFubini (row_entry row_body_at)
open RationalArithmetic (multiply)
open RationalFiberSum (grouped_at sendTo send_at)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra (integralRect isEq subst_isEq isEq_cases isEq_congr
  eq_of_isEq_one isEq_of_eq condVal_congr natCode_band_weight)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cellSelection (p a m z j K : PTm n) :=
  band (pieceIntegralBit p a m z K) (isEq (pieceCode p a m z K) j)

ipra_subst cellSelection [band,subst_pieceIntegralBit,subst_isEq,subst_pieceCode]

theorem cellSelection_cases (p a m z j K : PTm n) :
    Γ ⊢[PRAAx] Bit (cellSelection p a m z j K) :=
  band_bit (pieceIntegralBit_cases _ _ _ _ _) (isEq_cases _ _)

theorem cellSelection_iff (p a m z j K : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (cellSelection p a m z j K ≐ one)
      (integralRect p (pieceScaled p a m z K) m m ⋏ pieceCode p a m z K ≐ j) := by
  have both := band_iff (pieceIntegralBit_cases (Γ := Γ) p a m z K)
    (isEq_cases (pieceCode p a m z K) j)
  have ok := pieceIntegralBit_iff (Γ := Γ) p a m z K
  refine .andI ?_ ?_
  · ipra_enter [hit] with [both,ok]
    ipra_obtain ⟨good,eq⟩ := both.iffMp hit
    exact .andI (ok.iffMp good) (eq_of_isEq_one eq)
  ipra_enter [hit] with [both,ok]
  exact both.iffMpr (.andI (ok.iffMpr hit.andE₁) (isEq_of_eq hit.andE₂))

def selectedTerms (K W : PTm 2) : PTm 2 :=
  inst3 (sendTo (sampleCode K) (sampleWeight K W)) (sndT (var 1)) (var 0) (fstT (var 1))

private theorem selectedTerms_send (K W : PTm 2) (x j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (selectedTerms K W) i (pairT x j) ≐
      inst3 (sendTo (sampleCode K) (sampleWeight K W)) j i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x j] (selectedTerms K W) ≐ _
  simp only [selectedTerms,subst_inst3,subst_sndT,subst_fstT,Syn.subst_var,Matrix.cons_val]
  exact congrInst3 (sendTo (sampleCode K) (sampleWeight K W)) (snd_pair x j) (.eqRefl i) (fst_pair x j)

theorem selectedTerms_at (K W : PTm 2) (p a m z y w j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (selectedTerms K W) i (pairT (sampleArgs p a m z y w) j) ≐
      multiply (natCode (cellSelection p a m z j (inst2 K i y))) (inst2 W i w) := by
  refine (selectedTerms_send K W _ _ _).eqTrans ?_
  rw [send_at]
  exact (condVal_congr (isEq_congr (sampleCode_at K p a m z y w i) (.eqRefl j))
    (sampleWeight_at K W p a m z y w i) (.eqRefl scalarZero)).eqTrans
    (natCode_band_weight _ _ (isEq_cases _ _)).eqSymm

theorem cellMass_selectedTerms (K W : PTm 2) (p a m z N y w j : PTm n) :
    Γ ⊢[PRAAx] cellMass K W p a m z N y w j ≐
      sum (selectedTerms K W) N (pairT (sampleArgs p a m z y w) j) := by
  unfold cellMass
  refine (grouped_at _ _ _ _ _).eqTrans ?_
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_inst2,subst_sampleArgs]
  rw [← row_body_at]
  exact (row_entry _ _ _ _).eqTrans (selectedTerms_send K W _ _ _).eqSymm

#print axioms cellSelection_cases
#print axioms cellSelection_iff
#print axioms selectedTerms_at
#print axioms cellMass_selectedTerms

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
