import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealBlock

/-! # A row test with arbitrary free parameters

Check the word bound and evaluate the zero coset summand at that
word. This lets the lattice itself depend on a class address inside
a bounded search. At arity one the test recovers the counting rows. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band_bit band_iff)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_cases lt_bit_one_iff)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCosetCode (code subst_code)
open RationalGaugeMinimum (balanceBound subst_balanceBound)
open RationalIntegralAdjugate (weight subst_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A v i j k : PTm n}

def blockBit (E e d D A v k : PTm n) :=
  let X := blockValue e d D A v k
  let C := balanceBound d D e
  ltBit k (rowLimit d C v A) *
    (eqb (code A d (zeroMat d one)) (code A d X) * orbitBit E e d D C (weight A d*v) X)

ipra_subst blockBit [subst_blockValue,subst_balanceBound,subst_ltBit,subst_rowLimit,
  subst_eqb,subst_code,subst_zeroMat,subst_orbitBit,subst_weight]

theorem blockBit_cases (E e d D A v k : PTm n) : Γ ⊢[PRAAx] Bit (blockBit E e d D A v k) :=
  band_bit (lt_bit_cases _ _) (band_bit (Common.eqb_zero_or_one _ _) (orbitBit_cases _ _ _ _ _ _ _))

theorem blockBit_iff {Δ : List (Fm PTm 1)} (E e d D A v k : PTm 1) :
    Δ ⊢[PRAAx] Fm.iff (blockBit E e d D A v k ≐ one) (occupied E e d D A v k) := by
  let C := balanceBound d D e
  let L := rowLimit d C v A
  have h := band_iff (Γ := Δ) (lt_bit_cases k L)
    (memberGrid_cases E e d D C (weight A d*v) A (rowRadius d C v) k)
  have b := lt_bit_one_iff (Γ := Δ) k L
  rw [memberGrid_at] at h
  unfold occupied memberRows
  simp only [memberGrid_at]
  exact h.iffTrans (.iffI
    (.impI (.andI (b.wk.iffMp Prf.hyp0.andE₁) Prf.hyp0.andE₂))
    (.impI (.andI (b.wk.iffMpr Prf.hyp0.andE₁) Prf.hyp0.andE₂)))

#print axioms subst_blockBit
#print axioms blockBit_cases
#print axioms blockBit_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
