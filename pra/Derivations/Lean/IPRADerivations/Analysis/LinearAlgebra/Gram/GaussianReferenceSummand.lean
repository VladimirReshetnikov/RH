import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceCramer
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramHadamardReal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums

/-! In the weighted Cauchy–Binet formula no cancellation is possible. Any one row word gives a lower bound for the whole real determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMatrixFiniteSums (scalarData subst_scalarData)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalGaussianRealPart (realBody real_sum)
open RationalNonnegativeFiniteSums (entry_le_sum)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowWeightedCauchyBinet (weightedBody weighted_gram_cauchy_binet)
open private weighted_minor_real_nonnegative from IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramHadamardReal

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem summand_le (w : PTm 2) (A b m x u : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hu : Γ ⊢[PRAAx] lt u (pw b m)) :
    Γ ⊢[PRAAx] rationalLE (fstT (inst2 (weightedBody w) u (scalarData A x m b)))
      (determinantValue w A b m x) := by
  let f := weightedBody w
  let z := scalarData A x m b
  have pos : Γ ⊢[PRAAx] nonnegativeRows (realBody f) (pw b m) z := by
    ipra_enter [hi] with [hb] using [z,subst_scalarData,subst_inst2]
    ipra_scope i sh Δ shifting [A,b,m,x]
    simp only [RationalConvexSecants.nonnegative,f,realBody,inst2,subst_fstT]
    have a := (weighted_minor_real_nonnegative w A' b' m' x' i hb).andE₂
    simp only [inst2] at a
    exact a
  have e := (congrFst (weighted_gram_cauchy_binet w A b m x hb)).eqTrans (real_sum f (pw b m) z)
  have t := entry_le_sum (realBody f) u (pw b m) z hu pos
  refine rationalLE_congr ?_ e.eqSymm t
  simp only [realBody,inst2,subst_fstT,f,z]
  exact .eqRefl _

#print axioms summand_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

namespace LeanProofs.IPRA.Analysis.GaussianReferenceGram

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
  (summand_le)

end LeanProofs.IPRA.Analysis.GaussianReferenceGram
