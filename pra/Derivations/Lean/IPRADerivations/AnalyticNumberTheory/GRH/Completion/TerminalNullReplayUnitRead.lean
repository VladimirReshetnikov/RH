import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyProjected

/-! Compare the complete dot product against the sum of the powers whose
labels hit the requested coordinate. The labels need not be injective. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector coordinate_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (address subst_address address_lt volume subst_volume)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qmul subst_qmul)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at)
open HeckeColengthResidueAlgebra (product_congr)
open MinorSubst (powerSites subst_powerSites)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_dot (E : PTm 2) (p F S H Q b m d z Y s i k x l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i b)
    (hl : Γ ⊢[PRAAx] lt l F) (rows : Γ ⊢[PRAAx] unitDirections E F m Y k x) :
    Γ ⊢[PRAAx] qAgrees p (succ H)
      (visibleNat (entry (ReplaySource.dot p F S H Y (unitValues p F H Q b m d z) b m s i k) l))
      (unitSum E m x l (entry (powerSites (succ d) (visibleNat z) Q b m) s) i) := by

  have read := unit_dot_remainder p F S H Q b m d z Y s i k l hp hl
  refine q_agree_trans hp (visible_remainder p (succ H) _ _ hp read) ?_
  refine q_agree_congr (visible_sum dotBody m (unitArgs p F S H Q b m d z Y s i k l)).eqSymm
    (.eqRefl _) ?_
  refine q_agree_sum (embedBody (natCode dotBody)) (unitBody E) p (succ H) m
    (unitArgs p F S H Q b m d z Y s i k l)
    (unitData x l (entry (powerSites (succ d) (visibleNat z) Q b m) s) i) hp ?_
  ipra_enter [ha] with [hp,hs,hi,hl] using [subst_prime,subst_unitArgs,subst_unitData,
    subst_entry,subst_powerSites,subst_visibleNat]
  ipra_scope a sh Δ shifting [p,F,S,H,Q,b,m,d,z,Y,s,i,k,x,l]
  rw [visible_body_at]
  have dir := rows.allOpen.wk.impE ha
  have term := unit_dot_term p' F' S' H' Q' b' m' d' z' Y' s' i' k' l' a (inst2 E a x')
    hp hs hi hl ha dir.andE₁ dir.andE₂
  exact q_agree_congr (.eqRefl _) (unit_body_at E x' l' _ i' a).eqSymm term

#print axioms unit_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
