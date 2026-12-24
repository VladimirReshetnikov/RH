import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorBit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorTest

/-! # Testing a proposed multiplier by index and inclusion

After normalizing the denominator to the index of B we need just
one inclusion. The norm test guarantees that it is an equality. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bit_cases bounded_reflection)
open RationalCosetCode (columnsIn subst_columnsIn factorMatrix columns_of_factor
  sameLattice sameLattice_symm sameLattice_of_index)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight adj)
open RationalIntegralBlocks (integerRect integerBasis integer_mul integer_regular)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d A B X U V : PTm n}

def multiplierTest (E A B d X : PTm n) :=
  (norm E d X ≐ targetNorm A B d) ⋏ columnsIn (scaledTarget A B d) (multiplied E B d X) d d

ipra_subst multiplierTest [subst_norm,subst_targetNorm,subst_columnsIn,subst_scaledTarget,subst_multiplied]

ipra_bounded multiplierTest (E A B d X) as multiplierSyntax multiplier_formula
  using [RationalCosetCode.formula_columnsInB]

private def multiplierCode : BFm 5 := multiplierSyntax (var 0) (var 1) (var 2) (var 3) (var 4)

def multiplierBit (E A B d X : PTm n) := bit multiplierCode ![E,A,B,d,X]

ipra_subst multiplierBit [bit_subst]

theorem multiplierBit_cases (E A B d X : PTm n) : Γ ⊢[PRAAx] Bit (multiplierBit E A B d X) :=
  bit_cases multiplierCode _

theorem multiplierBit_iff (E A B d X : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (multiplierBit E A B d X ≐ one) (multiplierTest E A B d X) := by
  have h := bounded_reflection (Γ := Γ) multiplierCode ![E,A,B,d,X]
  rw [multiplierCode,multiplier_formula,subst_multiplierTest] at h
  exact h

theorem target_positive (pa : Γ ⊢[PRAAx] le one (weight A d))
    (pb : Γ ⊢[PRAAx] le one (weight B d)) :
    Γ ⊢[PRAAx] le one (targetNorm A B d) :=
  Common.one_le_mul _ _ (pw_one_le pb (pred d)) pa

theorem scaled_positive (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (weight (scaledTarget A B d) d) :=
  le_congr (.eqRefl _) (target_weight B ia hd).eqSymm
    (Common.one_le_mul _ _ pb (target_positive pa pb))

theorem multiplier_of_span (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (pa : Γ ⊢[PRAAx] le one (weight A d))
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hd : Γ ⊢[PRAAx] le one d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaledTarget A B d) d U V) :
    Γ ⊢[PRAAx] multiplierTest E A B d X :=
  .andI (homothety_norm base ia ib pb hd ix span)
    (columns_of_factor (integer_scale (weight B d) ia) (scaled_positive ia pa pb hd) hd
      (integer_mul (integer_regular base ix) ib) span.andE₂.andE₁ span.andE₂.andE₂.andE₂)

theorem span_of_multiplier (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (pa : Γ ⊢[PRAAx] le one (weight A d))
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hd : Γ ⊢[PRAAx] le one d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (test : Γ ⊢[PRAAx] multiplierTest E A B d X) :
    let S := scaledTarget A B d
    let M := multiplied E B d X
    let T := factorMatrix S M d d
    Γ ⊢[PRAAx] sameLattice M S d (adj T d) T := by
  have eq := ipra_chain [target_weight B ia hd, congrMul (.eqRefl (weight B d)) test.andE₁.eqSymm,
    ← multiplied_weight base ib ix]
  exact sameLattice_symm (sameLattice_of_index (integer_scale (weight B d) ia)
    (scaled_positive ia pa pb hd) (integer_mul (integer_regular base ix) ib) test.andE₂ eq)

#print axioms subst_multiplierTest
#print axioms multiplier_formula
#print axioms subst_multiplierBit
#print axioms multiplierBit_cases
#print axioms multiplierBit_iff
#print axioms target_positive
#print axioms scaled_positive
#print axioms multiplier_of_span
#print axioms span_of_multiplier

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
