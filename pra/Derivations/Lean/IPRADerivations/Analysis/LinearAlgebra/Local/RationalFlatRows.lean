import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRow
import IPRADerivations.Foundations.FiniteSetExponential

/-! # A rectangular count of class rows

At a fixed cutoff, a class address and a word suffice to identify
a row. Each class uses its own word test within the common width. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_lt pair_fst pair_snd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flatBit (E e d D v z : PTm n) :=
  let W := wordLimit e d D v
  classRow E e d D v (quo z W) (rem z W)

ipra_subst flatBit [subst_classRow,quo,rem,subst_wordLimit]

theorem flatBit_cases (E e d D v z : PTm n) :
    Γ ⊢[PRAAx] Bit (flatBit E e d D v z) :=
  classRow_cases _ _ _ _ _ _ _

theorem flat_entry {E e d D v z : PTm n} (on : Γ ⊢[PRAAx] flatBit E e d D v z ≐ one) :
    let W := wordLimit e d D v
    let i := quo z W
    let k := rem z W
    Γ ⊢[PRAAx] (classRow E e d D v i k ≐ one) ⋏ (i * W + k ≐ z) := by
  intro W i k
  exact .andI on ((congrAdd (mul_comm i W) (.eqRefl k)).eqTrans (div_mod_eq z W).eqSymm)

theorem flat_position {Δ : List (Fm PTm 1)} {E e d D v i k : PTm 1}
    (ord : Δ ⊢[PRAAx] orderData E e d D) (h : Δ ⊢[PRAAx] classRow E e d D v i k ≐ one) :
    let W := wordLimit e d D v
    let z := i * W + k
    Δ ⊢[PRAAx] lt z (classLimit d D * W) ⋏ (flatBit E e d D v z ≐ one) ⋏
      (quo z W ≐ i) ⋏ (rem z W ≐ k) := by
  ipra_rcases classRow_bounds ord h as ⟨hi,hk,_,_⟩
  have hw := Common.pos_of_one_le (lt_of_le_of_lt (zero_le k) hk)
  have left := pair_fst (i := i) hw hk
  have right := pair_snd (i := i) hw hk
  refine ipra_and [pair_lt hi hk, ?_, left, right]
  dsimp only [flatBit]
  ipra_rw [left,right] using [subst_classRow]
  exact h

#print axioms subst_flatBit
#print axioms flatBit_cases
#print axioms flat_entry
#print axioms flat_position

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
