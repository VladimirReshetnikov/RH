import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryClearance
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueZeroFold
import IPRADerivations.Core.BinderTactics

/-! A row on which the new linear form vanishes receives the zero
shear coefficient. This holds even if every possible pivot vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 3000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.BooleanizationCorollaries (nf inst2_nf)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (power_positive)
open HeckeColengthCarryClearance (negative_word_is_scaled)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (negativeWord)
open HeckeColengthPivotQuotient (quotientBit findQuotient)
open HeckeColengthQuotientSearch (quotientBound)
open HeckeColengthQuotientWitness (quotientProduct vector_agreement_reflect)
open HeckeColengthResidueZeroFold (packed_zero_coordinates product_vector_zero)
open TerminalJetResidueProducts (zeroCoordinates scaledCoordinates)
open private candidate_body_at candidateBody searchData from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotQuotient

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A zero right side passes at the very first quotient candidate. -/
theorem quotient_zero (P C X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hy : Γ ⊢[PRAAx] zeroCoordinates Y (width P)) :
    Γ ⊢[PRAAx] findQuotient P C X Y ≐ zero := by
  let Q := modulus P
  let d := width P
  have prod : Γ ⊢[PRAAx] zeroCoordinates (quotientProduct P C X zero) d :=
    product_vector_zero Q (productTable P C) d X _ (.orI₂ (packed_zero_coordinates Q d))
  have yes : Γ ⊢[PRAAx] quotientBit P C X Y zero ≐ one := by
    refine (vector_agreement_reflect (quotientProduct P C X zero) Y d).iffMpr ?_
    exact .allI (.impI ((prod.allOpen.wk.impE Prf.hyp0).eqTrans
      (hy.allOpen.wk.impE Prf.hyp0).eqSymm))
  have head := (candidate_body_at P C X Y zero).eqTrans yes
  have ok : Γ ⊢[PRAAx] inst2 (nf candidateBody) zero (searchData P C X Y) ≐ zero := by
    rw [inst2_nf]
    exact (congrMonus (.eqRefl one) head).eqTrans (monus_self one)
  have bound : Γ ⊢[PRAAx] lt zero (quotientBound P) := power_positive Q d hq
  exact le_antisymm (Search.search_found ok bound).andE₂.andE₂ (zero_le _)

/-- The actual negative quotient supplied to the pivot matrix has
zero coordinates, hence its product with any previous row vanishes. -/
theorem negative_quotient_zero (P C X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hy : Γ ⊢[PRAAx] zeroCoordinates Y (width P)) :
    Γ ⊢[PRAAx] zeroCoordinates (negativeWord P (findQuotient P C X Y)) (width P) := by
  have scaled := negative_word_is_scaled P zero hq
  have gone := packed_zero_coordinates (Γ := Γ) (modulus P) (width P)
  have eq : Γ ⊢[PRAAx] negativeWord P zero ≐ negativeWord P (findQuotient P C X Y) := by
    ipra_congr (negativeWord (var 0) (var 1) : PTm 2)
      with [.eqRefl P, (quotient_zero P C X Y hq hy).eqSymm]
  refine TerminalJetResidueProducts.zero_coordinates_congr _ eq ?_
  unfold zeroCoordinates
  refine .allI (.impI ?_)
  let live := lt (var 0) (Syn.shift (width P))
  have hi : (live :: Γ.map Fm.shift) ⊢[PRAAx] live := Prf.hyp0
  have term := scaled.allOpen.wk.impE hi
  have z := gone.allOpen.wk.impE hi
  exact term.eqTrans ((congrAp2 remF (mul_eq_zero_of_right z) (.eqRefl _)).eqTrans (rem_zero _))

#print axioms quotient_zero
#print axioms negative_quotient_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
