import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCramerColumn
import IPRADerivations.Foundations.RuntimePermutationInverse

/-! A nonidentity permutation moves a column other than the one
being replaced. If the first mismatching index is the replacement
column itself, its image supplies a second mismatching index by
injectivity. This gives a zero factor in every other Leibniz term. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCramerColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound permutationBit count
  retained_position_unique retained_valid retained_bound horizon checker_reflection)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse (digit_injective)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianPolynomialDeterminant (wordCode)
open GaussianScalarDeterminant (rawProduct factorBody factorData factor_body_at signedTerm)
open GaussianScalarIdentityDeterminant (identityWord identityRank identity_rank_bound identity_rank_word
  matchBody match_body_at different_word_fails)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N t i w r : PTm n}

theorem zero_factor (G j : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (ne : Γ ⊢[PRAAx] neg (digit N w i ≐ i)) (off : Γ ⊢[PRAAx] neg (i ≐ t)) :
    Γ ⊢[PRAAx] rawProduct (replace G N t j) N w ≐ qzero := by
  refine GaussianRationalProductAlgebra.product_zero_at factorBody N i
    (factorData (replace G N t j) N w) hi ?_
  exact (factor_body_at _ _ _ _).eqTrans ((miss _ _ (digit_bound _ _ _ hi) hi off).eqTrans
    (GaussianRationalLagrangeCardinals.delta_unequal _ _ ne))

theorem other_product (G t j : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon N))
    (hp : Γ ⊢[PRAAx] permutationBit N w ≐ one)
    (h : Γ ⊢[PRAAx] neg (w ≐ identityWord N)) :
    Γ ⊢[PRAAx] rawProduct (replace G N t j) N w ≐ qzero := by
  have bad := Foundations.BoundedReflection.all_fail (f := matchBody) (different_word_fails _ _ hw h)
  let i := Search.mu matchBody N (pairT N w)
  have hi : Γ ⊢[PRAAx] lt i N := bad.andE₁
  have ne : Γ ⊢[PRAAx] neg (digit N w i ≐ i) :=
    Valuation.ne_of_eqb_zero ((match_body_at _ _ _).eqSymm.eqTrans bad.andE₂)
  ipra_rcases eq_or_ne i t as eq | off with [hp,hi,ne]
  · have hc := digit_bound N w i hi
    exact zero_factor _ _ hc
      (.impI (ne.wk.impE (digit_injective _ _ _ _ hp.wk hc.wk hi.wk .hyp0)))
      (.impI (ne.wk.impE (Prf.hyp0.eqTrans eq.wk.eqSymm)))
  exact zero_factor _ _ hi ne off

theorem other_term (G t j : PTm n) (hr : Γ ⊢[PRAAx] lt r (count N))
    (h : Γ ⊢[PRAAx] neg (r ≐ identityRank N)) :
    Γ ⊢[PRAAx] signedTerm (replace G N t j) N r ≐ qzero := by
  have ne : Γ ⊢[PRAAx] neg (wordCode N r ≐ identityWord N) :=
    .impI (h.wk.impE (retained_position_unique _ _ _ hr.wk (identity_rank_bound _)
      (Prf.hyp0.eqTrans (identity_rank_word _).eqSymm)))
  have hp := (checker_reflection _ _).iffMpr (retained_valid _ _ hr)
  exact (qmul_congr (.eqRefl _) (other_product G t j (retained_bound _ _ hr) hp ne)).eqTrans
    (qmul_zero_right _)

#print axioms other_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCramerColumn
