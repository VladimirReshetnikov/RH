import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockIndicator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClassList

/-! # Rows indexed by a class address and a word

The bit checks both the class and its own word bound. The uniform
bound permits a rectangular enumeration even when the chosen lattices
have different determinants. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band_bit band_iff)
open RationalColumnSearch (radix subst_radix)
open RationalGaugeMinimum (balanceBound subst_balanceBound)

variable {n : ℕ}

def wordLimit (e d D v : PTm n) :=
  pw (radix (rowRadius d (balanceBound d D e) v) * classBound d D) d

def classRow (E e d D v i k : PTm n) :=
  classBit E e d D i * blockBit E e d D (classBasis d D i) v k

def classSize (E e d D v i k : PTm n) :=
  blockSize E e d D (classBasis d D i) v k

ipra_subst wordLimit [subst_radix,subst_rowRadius,subst_balanceBound,subst_classBound]
ipra_subst classRow [subst_classBit,subst_blockBit,subst_classBasis]
ipra_subst classSize [subst_blockSize,subst_classBasis]

theorem classRow_cases {Δ : List (Fm PTm n)} (E e d D v i k : PTm n) :
    Δ ⊢[PRAAx] Bit (classRow E e d D v i k) :=
  band_bit (classBit_cases _ _ _ _ _) (blockBit_cases _ _ _ _ _ _ _)

variable {Γ : List (Fm PTm 1)} {E e d D A v i j k l : PTm 1}

theorem classRow_iff (E e d D v i k : PTm 1) :
    Γ ⊢[PRAAx] Fm.iff (classRow E e d D v i k ≐ one)
      ((classBit E e d D i ≐ one) ⋏ occupied E e d D (classBasis d D i) v k) := by
  have b := blockBit_iff (Δ := Γ) E e d D (classBasis d D i) v k
  refine (band_iff (classBit_cases _ _ _ _ _) (blockBit_cases _ _ _ _ _ _ _)).iffTrans ?_
  exact .iffI (.impI (.andI Prf.hyp0.andE₁ (b.wk.iffMp Prf.hyp0.andE₂)))
    (.impI (.andI Prf.hyp0.andE₁ (b.wk.iffMpr Prf.hyp0.andE₂)))

theorem classRow_bounds (ord : Γ ⊢[PRAAx] orderData E e d D)
    (h : Γ ⊢[PRAAx] classRow E e d D v i k ≐ one) :
    Γ ⊢[PRAAx] lt i (classLimit d D) ⋏ lt k (wordLimit e d D v) ⋏
      le one (classSize E e d D v i k) ⋏ le (classSize E e d D v i k) v := by
  ipra_rcases (classRow_iff _ _ _ _ _ _ _).iffMp h as ⟨hi,hk⟩
  ipra_rcases class_entry ord hi as ⟨top,a,bound⟩
  ipra_rcases block_spec ord a hk as ⟨_,_,_,lo,up⟩
  exact ipra_and [top,lt_of_lt_of_le hk.andE₁ (pw_le_pw d (mul_le_mul_left _ bound)),lo,up]

#print axioms subst_wordLimit
#print axioms subst_classRow
#print axioms subst_classSize
#print axioms classRow_cases
#print axioms classRow_iff
#print axioms classRow_bounds

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
