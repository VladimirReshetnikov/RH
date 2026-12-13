import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateSum

/-! A full lifted product with any fixed multiplier agrees with the Gaussian contraction. The comparison precision may be lower than the packet precision. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalFubini (rowSumBody row_sum_at rowBody row_entry columnBody column_entry
  columnSumBody column_sum_at columnFirst rowFirst fubini subst_column subst_row)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tupleBody tupleData tuple_body_at subst_tupleData
  rowProduct subst_rowProduct tupleSum expansion_total)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open MinorLift (scalarBody scalar_at factorBody factor_at basis subst_basis
  fixedData subst_fixedData points subst_points point_at subst_left)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem interpolate_product (p k F S H Q A l J c U T X D : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hk : Γ ⊢[PRAAx] le k (succ H)) (hl : Γ ⊢[PRAAx] lt l F)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (rows : Γ ⊢[PRAAx] rowsAgree p k F Q J c U T X D) :
    Γ ⊢[PRAAx] qAgrees p k
      (visibleNat (entry (liftMul p F S H A (bandProduct p F S H T Q)) l))
      (contraction X D Q (MinorLift.fixedData p F S H Q A l J c U) F (succ U)) := by
  have eq := projected_product p F S H Q A T l hp hF hl
  exact q_agree_trans hp (q_agree_mono hp hk (visible_remainder p (succ H) _ _ hp eq.eqSymm))
    (interpolate_sum p k F S H Q A l J c U T X D hp hF rows ok)

variable {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1)

def localRows (P T Y d z : PTm 1) :=
  rowsAgree a.p (succ P) a.degree a.Q a.J a.spacing (MinorLift.horizon a) Y
    (matrix a T d z) a.records

def lifted (P b Y : PTm 1) :=
  liftMul a.p a.degree a.S (succ P) (a.commonFactor (succ P) b)
    (bandProduct a.p a.degree a.S (succ P) Y a.Q)

theorem interpolate_network (P b l T Y d z : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hl : Δ ⊢[PRAAx] lt l a.degree)
    (ok : Δ ⊢[PRAAx] MinorSite.valid a.records a.Q)
    (rows : Δ ⊢[PRAAx] localRows a P T Y d z) :
    Δ ⊢[PRAAx] qAgrees a.p (succ P) (visibleNat (entry (lifted a P b Y) l))
      (expanded a P b l T d z) :=
  interpolate_product a.p (succ P) a.degree a.S (succ P) a.Q (a.commonFactor (succ P) b) l
    a.J a.spacing (MinorLift.horizon a) Y (matrix a T d z) a.records hp (a.positive hp)
    (le_succ_self _) hl ok rows

#print axioms interpolate_product
#print axioms interpolate_network

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
