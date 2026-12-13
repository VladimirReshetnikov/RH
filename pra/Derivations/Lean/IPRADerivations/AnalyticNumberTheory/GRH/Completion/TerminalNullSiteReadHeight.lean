import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadBlock

/-! Sum the individual minor degree bounds in the same order as the raw replay product. -/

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
open MinorSubst (powerSites subst_powerSites minorAt subst_minorAt minorProd subst_minorProd
  fitsSource subst_fitsSource actionData subst_actionData minorProductBody minor_product_at)
open MinorSite (siteValues subst_siteValues)
open ReplayLinear (unitValues subst_unitValues)
open ReplaySource (minor subst_minor rawProduct subst_rawProduct rawBody rawData subst_rawData raw_body_at)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum forwardHeightBody full_trace_height_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weight : PTm 2 := sndT (entry (fstT (var 1)) (var 0)) * sndT (var 1)

theorem weight_at (V B j : PTm n) :
    Γ ⊢[PRAAx] inst2 weight j (pairT V B) ≐ sndT (entry V j)*B := by
  ipra_eval [weight,subst_entry]

theorem height_sum (V B D : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF weight) D (pairT V B) ≐ traceHeightSum V D D * B := by
  refine Prf.eqTrans ?_ (congrMul (full_trace_height_sum V D).eqSymm (.eqRefl B))
  ipra_induct_upto D
  · ipra_rw [sum_zero,sum_zero,zero_mul]
  · ipra_step [ih,_hi]
    ipra_scope j sh Δ shifting [V,B]
    have e := sum_succ' (Γ := Δ) forwardHeightBody j V'
    simp only [forwardHeightBody,inst2,subst_entry,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one] at e
    ipra_rw [sum_succ' weight,e,weight_at,add_mul,ih]

theorem height_lt (V B D F j : PTm n)
    (size : Γ ⊢[PRAAx] lt (traceHeightSum V D D * B) F) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] lt (sndT (entry V j) * B) F :=
  lt_of_le_of_lt (le_congr (weight_at V B j) (height_sum V B D)
    (sum_term_le weight (x := pairT V B) hj)) size

#print axioms weight_at
#print axioms height_sum
#print axioms height_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
