import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussCombination
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAdjugateIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegralResidue

/-! Reduce the integral adjugate identity modulo any positive q.
The residue of the signed determinant is retained, even for
negative determinants. Products are taken before reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadNeighborAdjugate (adjugate subst_adjugate)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianTranslatedNonconstant (recode_eq)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_canonical signed_one signed_zero)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

def disc (M d q : PTm n) := residue (scalarDet M d) q

def summand : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let c := sndT (sndT b)
  residue (cell (fstT b) (fstT c) (var 0)) a *
    residue (cell (fstT (sndT b)) (var 0) (sndT c)) a

def dot (M d q i j : PTm n) :=
  ap2 (sumF summand) d (pairT q (scalarData (adjugate M d) M i j))

ipra_subst disc [subst_scalarDet,subst_residue]
ipra_subst dot [subst_scalarData,subst_adjugate]

theorem term_at (X M q i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 summand k (pairT q (scalarData X M i j)) ≐
      residue (cell X i k) q * residue (cell M k j) q := by
  ipra_eval [summand,scalarData,subst_cell,subst_residue]

theorem natural (q t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] holds (signed t zero) q t := by
  have h := SpreadNeighborIntegralResidue.read hq (recode_eq _ (signed_canonical t zero))
  exact .andI h.andE₁ (h.andE₂.eqTrans (congrAp2 remF
    ((congrAdd (.eqRefl _) (mul_zero _)).eqTrans (add_zero _)) (.eqRefl _)))

theorem indicator (q i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] holds (GaussianRationalFiberVandermonde.delta i j) q (eqb i j) := by
  ipra_rcases eq_or_ne i j as u | v with [hq]
  · ipra_rw [(delta_equal _ _ u).eqTrans signed_one.eqSymm,eqb_of_eq u] using [subst_holds]
    exact natural _ _ hq
  · ipra_rw [(delta_unequal _ _ v).eqTrans signed_zero.eqSymm,eqb_of_ne v] using [subst_holds]
    exact natural _ _ hq

theorem adjugate_mod {M d q i j : PTm n} (hq : Γ ⊢[PRAAx] le one q)
    (g : Γ ⊢[PRAAx] integral M d) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rem (dot M d q i j) q ≐ rem (disc M d q * eqb i j) q := by
  have a := SpreadNeighborAdjugate.integral_adjugate g
  have t := SpreadNeighborIntegralResidue.total scalarBody summand d
    (scalarData (adjugate M d) M i j) (pairT q (scalarData (adjugate M d) M i j)) q hq (by
      ipra_enter [hk] with [hq,g,a,hi,hj] using [subst_integral,subst_holds,subst_scalarData,subst_adjugate]
      ipra_rw [scalar_body_at,term_at] using [subst_holds]
      exact SpreadNeighborIntegralResidue.multiply hq (.andI (SpreadNeighborResidueMatrix.entry a hi hk) (.eqRefl _))
        (.andI (SpreadNeighborResidueMatrix.entry g hk hj) (.eqRefl _)))
  have id := (SpreadMatrixTrace.read (SpreadNeighborAdjugate.identity M d) hi hj).eqTrans
    (SpreadNeighborDiscriminantMatrix.diagonal_at _ hi hj)
  have u := (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans id
  ipra_rw [u] at t using [subst_holds]
  exact t.andE₂.eqSymm.eqTrans (SpreadNeighborIntegralResidue.multiply hq
    (.andI (SpreadNeighborIntegralDeterminant.determinant g) (.eqRefl _)) (indicator q i j hq)).andE₂

end Cofactor

#print axioms Cofactor.adjugate_mod

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
