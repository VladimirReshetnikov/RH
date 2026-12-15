import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionVisible
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyProjected

/-! Track the supported degree and the Gaussian sample together. The residue
comparison allows arbitrary Gaussian representatives for the samples. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalFiniteProduct (qprod product_zero product_succ subst_qprod)
open GaussianRationalFiniteSum (sum subst_sum)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realizes (p F H z d A x : PTm n) :=
  low F A d ⋏ qAgrees p (succ H) (visibleNat (value F A z)) x
ipra_subst realizes [subst_low,subst_qAgrees,subst_visibleNat,subst_value]

theorem visible_of_rem (p k a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] rem a (pw p k) ≐ rem b (pw p k)) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat a) (visibleNat b) :=
  q_agree_trans hp (q_agree_symm hp (visible_remainder _ _ _ _ hp (.eqRefl _)))
    (visible_remainder _ _ _ _ hp h)

theorem realize_mul (p F S H z d e A B x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (room : Γ ⊢[PRAAx] lt (d+e) F)
    (ha : Γ ⊢[PRAAx] realizes p F H z d A x) (hb : Γ ⊢[PRAAx] realizes p F H z e B y) :
    Γ ⊢[PRAAx] realizes p F H z (d+e) (liftMul p F S H A B) (qmul x y) := by
  refine .andI (degree_mul _ _ _ _ _ _ _ _ hp ha.andE₁ hb.andE₁ room) ?_
  have eval := value_mul p F S H A B d e z hp ha.andE₁ hb.andE₁ room
  refine q_agree_trans hp (visible_of_rem _ _ _ _ hp eval) ?_
  exact q_agree_congr (visible_mul _ _).eqSymm (.eqRefl _)
    (q_agree_mul hp (visible_integral _ _ hp) (visible_integral _ _ hp) ha.andE₂ hb.andE₂)

theorem realize_unit (p F S H z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] realizes p F H z zero (unit (liftPacket p F S H)) GaussianRationalSyntheticDivision.qone := by
  ipra_rw [lift_unit_monomial p F S H hp hF] using [subst_realizes]
  refine .andI (degree_basis _ _) (q_agree_congr ?_ (.eqRefl _) (q_agree_self _ _ hp))
  exact ((visible_congr ((value_basis _ _ _ hF).eqTrans (pw_zero z))).eqTrans
    RationalGaussianEmbedding.embed_one).eqSymm

#print axioms visible_of_rem
#print axioms realize_mul
#print axioms realize_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
