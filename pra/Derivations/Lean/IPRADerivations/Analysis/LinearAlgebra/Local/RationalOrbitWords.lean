import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCenteredInjection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitDilationCounts

/-! # Words counted in a centered box

At side 2H+1, translating by the all-H column gives the centered
decoder. Every qualifying column in range is recovered by its own
index and any other index for that column must coincide with it. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnSearch (read read_integer index count index_congr index_read)
open RationalMatrixAlgebra (matEq)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (isRatAlg)
open RationalColumnSearch (radix center subst_read)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n} {R H t q : PTm n}

def orbitWord (E e d D C t H k : PTm n) := orbitBit E e d D C t (read d H k)

ipra_subst orbitWord [subst_orbitBit,subst_read]

def wordGrid (E e d D C t H : PTm 1) :=
  orbitGrid E e d D C t (RationalDigitColumns.column d (radix H) (center d H)) (radix H)

def wordCount (E e d D C t H : PTm 1) := ap2 (sumF (wordGrid E e d D C t H)) (count d H) (var 0)

theorem wordGrid_at (E e d D C t H k : PTm 1) :
    inst2 (wordGrid E e d D C t H) k (var 0) = orbitWord E e d D C t H k :=
  orbitGrid_at _ _ _ _ _ _ _ _ _

theorem wordCount_eq (E e d D C t H : PTm 1) :
    wordCount E e d D C t H =
      orbitBoxCount E e d D C t (RationalDigitColumns.column d (radix H) (center d H)) (radix H) := rfl

theorem accepted_index (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] orbitBit E e d D C t X ≐ one)
    (ht : Γ ⊢[PRAAx] le t (pw R d)) (wide : Γ ⊢[PRAAx] le (C * R) H) :
    let j := index X d H
    Γ ⊢[PRAAx] lt j (count d H) ⋏ (orbitWord E e d D C t H j ≐ one) ⋏ matEq (read d H j) X d one := by
  have box := orbitBit_box base ix hd h ht wide
  have same := orbitBit_congr D C t alg base ie (read_integer d H _) ix box.andE₂
  exact .andI box.andE₁ (.andI (same.eqTrans h) box.andE₂)

theorem unique_index (ix : Γ ⊢[PRAAx] integerRect X d one)
    (hk : Γ ⊢[PRAAx] lt k (count d H)) (eq : Γ ⊢[PRAAx] matEq X (read d H k) d one) :
    Γ ⊢[PRAAx] index X d H ≐ k :=
  (index_congr H ix (read_integer d H k) eq).eqTrans (index_read hk)

#print axioms subst_orbitWord
#print axioms wordGrid_at
#print axioms wordCount_eq
#print axioms accepted_index
#print axioms unique_index

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
