import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstEvaluation

/-! A single degree-zero term initializes powers and products. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def initial (p F S H : PTm n) := make (var 1) one (pairT zero (unit (liftPacket p F S H)))
ipra_subst initial [subst_make,subst_unit,subst_liftPacket]

theorem initial_term (p F S H : PTm n) :
    Γ ⊢[PRAAx] term (initial p F S H) zero ≐ pairT zero (unit (liftPacket p F S H)) := by
  refine (term_make (var 1) one _ zero (le_refl one)).eqTrans ?_
  exact .eqRefl _

theorem initial_at (p F S H z l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody weights vectors) zero
      (pairT (pairT (initial p F S H) z) l) ≐ one * entry (unit (liftPacket p F S H)) l := by
  have e := initial_term (Γ := Γ) p F S H
  refine (coordinate_at _ _ _ _).eqTrans (congrMul ?_ (entry_congr ?_ (.eqRefl _)))
  · exact (congrAp2 powF ((congrFst e).eqTrans (fst_pair _ _)) (.eqRefl z)).eqTrans (pw_zero z)
  · exact (congrSnd e).eqTrans (snd_pair _ _)

theorem eval_initial (p F S H z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] eval (pw p (succ H)) F (initial p F S H) z ≐ unit (liftPacket p F S H) := by
  have e := lift_fields (Γ := Γ) p F S H
  have h := lift_positive p F S H hp
  let T := liftPacket p F S H
  have align : Γ ⊢[PRAAx] eval (modulus T) (width T) (initial p F S H) z ≐
      eval (pw p (succ H)) F (initial p F S H) z := by
    ipra_rw [e.andE₁,e.andE₂] using [subst_eval]
  refine align.eqSymm.eqTrans ?_
  unfold T
  refine packed_vectors_eq_of_entries (width (liftPacket p F S H)) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [h] using [modulus,width,subst_unit,subst_liftPacket,subst_initial,subst_eval]
  ipra_scope i sh Δ shifting [p,F,S,H,z]
  refine (weighted_vector_at weights vectors (modulus (liftPacket p' F' S' H')) _
    (count (initial p' F' S' H')) (pairT (initial p' F' S' H') z') i hl).eqTrans
    (Prf.eqTrans ?_ (ReplaySource.unit_reduced (liftPacket p' F' S' H') i h hl).eqSymm)
  refine congrAp2 remF ?_ (.eqRefl _)
  have c : Δ ⊢[PRAAx] count (initial p' F' S' H') ≐ succ zero := count_make _ _ _
  ipra_rw [c,sum_succ',sum_zero,zero_add]
  exact initial_at _ _ _ _ _ _

#print axioms initial_term
#print axioms initial_at
#print axioms eval_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
