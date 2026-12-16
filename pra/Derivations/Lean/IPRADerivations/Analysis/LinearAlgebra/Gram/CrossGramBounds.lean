import IPRADerivations.Analysis.LinearAlgebra.Gram.CrossGramCauchySchwarz

/-! # Clearing the cross Gram bound with independent denominators -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossGramCauchySchwarz

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalL1 (nonnegative_of_representation nonnegative_of_lower)
open GaussianRationalMetric (qnormSq comparison_to_cleared)
open GaussianRationalSyntheticBounds (natCode_nonnegative)
open GaussianScalarDeterminant (scalarDet)
open RationalArgmin (rationalLE transitive)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowMinorGram (crossGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A lower bound on the squared modulus of a cross determinant forces
a lower bound on the product of any two upper bounds for the self determinants. -/
theorem cross_gram_cleared (w : PTm 2) (X Y b N x A D B E U V : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le one E) (hV : Γ ⊢[PRAAx] le one V)
    (hX : Γ ⊢[PRAAx] rationalLE (determinantValue w X b N x) (normalize (ZT.ofNat A) D))
    (hY : Γ ⊢[PRAAx] rationalLE (determinantValue w Y b N x) (normalize (ZT.ofNat B) E))
    (low : Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat U) V)
      (qnormSq (scalarDet (crossGram w X Y b N x) N))) :
    Γ ⊢[PRAAx] le (U*(D*E)) (V*(A*B)) := by
  have a := normalize_preserves_value (ZT.ofNat A) D hD
  have b' := normalize_preserves_value (ZT.ofNat B) E hE
  have posY := nonnegative_of_lower _ _ (natCode_nonnegative zero)
    (weighted_gram_real_nonnegative w Y b N x hb).andE₂
  have caps := RationalAlgebra.multiply_monotone₂ _ _ _ _ posY
    (nonnegative_of_representation _ A D hD a) hX hY
  have bound := transitive low (transitive (cross_gram_determinant_schwarz w X Y b N x hb) caps)
  refine le_congr (mul_comm _ _) (mul_comm _ _)
    (comparison_to_cleared _ _ U (A*B) V (D*E) (normalize_preserves_value _ _ hV) ?_ bound)
  refine GaussianRationalHorner.scalar_congr (.eqRefl _) ?_ (.eqRefl _)
    (RationalRepresentations.represents_multiply _ _ _ _ _ _ a b')
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]

#print axioms cross_gram_cleared

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossGramCauchySchwarz
