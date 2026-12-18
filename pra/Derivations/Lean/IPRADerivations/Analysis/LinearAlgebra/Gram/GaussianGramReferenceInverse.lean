import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramProductError

/-! Reuse the right inverse of an exact reference matrix at
a nearby sample. The mesh demand is linear in the inverse
bound and the entrywise error numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicFactorBounds (entryBounds entryDistances rowDistances
  entry_bound_at entry_distance_at subst_entryBounds subst_entryDistances)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMatrixFiniteSums (matrixProduct scalarDot product_lookup scalar_body_at
  subst_matrixProduct subst_scalarData)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable identity_lookup
  identityEntries identity_entry_at subst_identityEntries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseDemand (m H E : PTm n) := succ (m*(H*E)*tolerance m)

private theorem shrink (A C m P R T : PTm n) (ht : Γ ⊢[PRAAx] le one T)
    (hr : Γ ⊢[PRAAx] le (succ (P*T)) R) (e : Γ ⊢[PRAAx] entryDistances A C m P R) :
    Γ ⊢[PRAAx] entryDistances A C m one T := by
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [e,hr,ht] using [subst_entryDistances]
  have d := entry_distance_at _ _ _ _ _ _ _ e hi hj
  exact distance_radius_mono _ _ _ _ _ _ (le_trans (Common.one_le_succ _) hr) ht
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (le_succ_self _) hr)) d

theorem reference_inverse (A C X m E R H : PTm n)
    (hr : Γ ⊢[PRAAx] le (inverseDemand m H E) R)
    (e : Γ ⊢[PRAAx] entryDistances A C m E R)
    (hh : Γ ⊢[PRAAx] le one H) (b : Γ ⊢[PRAAx] entryBounds X m H)
    (z : Γ ⊢[PRAAx] identityEntries (matrixProduct C X m) m) :
    Γ ⊢[PRAAx] rightInverseTest A X m H := by
  have hd := le_trans (Common.one_le_succ _) hr
  exact .andI hh (.andI b (shrink _ _ _ _ _ _ (Common.one_le_succ _) hr
    (residual_of_inverse A C X m E R H hd e b z)))

#print axioms reference_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

namespace LeanProofs.IPRA.Analysis.GaussianGramEstimates

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
  (dot_error residual_of_inverse inverseDemand reference_inverse)

end LeanProofs.IPRA.Analysis.GaussianGramEstimates
