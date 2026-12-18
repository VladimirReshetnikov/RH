import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramVariation
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramApproximateInverse
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceCramer

/-! Give the inverse a price using only the dimensions, a radius for the original table, and a reciprocal bound for its Gram determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicFactorBounds (entryBounds rowBounds)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalLowerBounds (lower)
open GaussianScalarDeterminant (scalarDet)
open SpreadOrthogonalProjector (gram subst_gram)
open TerminalRowGramVariation (entriesBounded subst_entriesBounded weightsBounded weighted_gram_entry_bound)
open TerminalReferenceGram (height_of_lower inversePrice)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gramRadius (b R : PTm n) := succ (b*(R*R))

ipra_subst gramRadius

theorem gram_radius (Y b m R : PTm n) (a : Γ ⊢[PRAAx] entriesBounded Y b m R) :
    Γ ⊢[PRAAx] entryBounds (gram Y b m) m (gramRadius b R) := by
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [a] using [subst_cell,subst_gram,subst_entriesBounded,subst_gramRadius]
  ipra_scope [i,j] sh Δ shifting [Y,b,m,R]
  have w : Δ ⊢[PRAAx] weightsBounded one b' zero one := by
    ipra_enter [ht]
    simp only [inst2,one,PTm.subst_succ,PTm.subst_zero]
    exact le_refl _
  have e := weighted_gram_entry_bound one Y' b' m' zero R' one i j a w hi hj
  exact bounded_radius_mono_one
    (le_congr (congrMul (.eqRefl b') (one_mul _)).eqSymm (.eqRefl _) (le_succ_self _)) e

def framePrice (b m R U : PTm n) := inversePrice m (gramRadius b R) U

theorem height_from_determinant (Y b m R U : PTm n) (a : Γ ⊢[PRAAx] entriesBounded Y b m R)
    (hu : Γ ⊢[PRAAx] le one U) (d : Γ ⊢[PRAAx] lower (scalarDet (gram Y b m) m) one U) :
    Γ ⊢[PRAAx] le (TerminalReferenceGram.height Y b m) (framePrice b m R U) :=
  height_of_lower _ _ _ _ _ (Common.one_le_succ _) hu (gram_radius _ _ _ _ a) d

theorem height_from_test (Y b m R X H : PTm n) (a : Γ ⊢[PRAAx] entriesBounded Y b m R)
    (h : Γ ⊢[PRAAx] rightInverseTest (gram Y b m) X m H) :
    Γ ⊢[PRAAx] le (TerminalReferenceGram.height Y b m) (framePrice b m R (two*detCap m H)) :=
  height_from_determinant Y b m R _ a (Common.one_le_mul _ _ Common.one_le_two (le_add_left _ _))
    (inverse_floor _ _ _ _ h)

#print axioms gram_radius
#print axioms height_from_determinant
#print axioms height_from_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

namespace LeanProofs.IPRA.Analysis.GaussianGramEstimates

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
  (gramRadius subst_gramRadius gram_radius framePrice height_from_determinant height_from_test)

end LeanProofs.IPRA.Analysis.GaussianGramEstimates
