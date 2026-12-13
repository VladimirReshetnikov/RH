import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadEvaluate

/-! Evaluation at an ordinary integer commutes with addition and scalar multiplication modulo q. -/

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
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at
  weighted_vector_succ weighted_vector_zero_coordinates)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem value_add (q F A B z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (value F (sumVector q F A B) z) q ≐ rem (value F A z + value F B z) q := by
  refine rem_sum_add _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hl] with [hq] using [subst_sumVector]
  ipra_scope l sh Δ shifting [q,F,A,B,z]
  have eq := rem_eq_of_eq_rem (Common.pos_of_one_le hq) (sum_vector_at q' F' A' B' l hl)
  refine (congrAp2 remF (value_at _ _ _) (.eqRefl _)).eqTrans ?_
  refine (rem_mul_congr (Common.pos_of_one_le hq) eq (.eqRefl _)).eqTrans ?_
  exact congrAp2 remF ((add_mul _ _ _).eqTrans
    (congrAdd (value_at _ _ _).eqSymm (value_at _ _ _).eqSymm)) (.eqRefl _)

theorem value_scale (q F c A z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (value F (scalarVector q F c A) z) q ≐ rem (c * value F A z) q := by
  refine rem_sum_factor _ _ _ _ _ _ _ hq ?_
  ipra_enter [hl] with [hq] using [subst_scalarVector]
  ipra_scope l sh Δ shifting [q,F,A,c,z]
  have eq := rem_eq_of_eq_rem (Common.pos_of_one_le hq) (scalar_vector_at q' F' c' A' l hl)
  refine (congrAp2 remF (value_at _ _ _) (.eqRefl _)).eqTrans ?_
  refine (rem_mul_congr (Common.pos_of_one_le hq) eq (.eqRefl _)).eqTrans ?_
  exact congrAp2 remF ((mul_assoc _ _ _).eqTrans
    (congrMul (.eqRefl _) (value_at _ _ _).eqSymm)) (.eqRefl _)

def term (w f : PTm 2) : PTm 2 :=
  inst2 w (var 0) (sndT (var 1)) *
    value (fstT (fstT (var 1))) (inst2 f (var 0) (sndT (var 1))) (sndT (fstT (var 1)))

theorem term_at (w f : PTm 2) (F z x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (term w f) i (pairT (pairT F z) x) ≐ inst2 w i x * value F (inst2 f i x) z := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT (pairT F z) x] (term w f) ≐ _
  simp only [term,PTm.subst_mul,subst_value,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT F z) x
  have b := snd_pair (Γ := Γ) (pairT F z) x
  refine congrMul (congrInst2 w (.eqRefl i) b) ?_
  ipra_congr (value (var 0) (var 1) (var 2) : PTm 3)
    with [a.fstE,congrInst2 f (.eqRefl i) b,a.sndE] using [subst_value]

theorem value_weighted (w f : PTm 2) (q F N x z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (value F (weightedVector w f q F N x) z) q ≐
      rem (ap2 (sumF (term w f)) N (pairT (pairT F z) x)) q := by
  ipra_induct_upto N using [subst_value,subst_weightedVector]
  · have e := value_zero F _ z (weighted_vector_zero_coordinates (Γ := Γ) w f q F x)
    exact congrAp2 remF (e.eqTrans (sum_zero _ _).eqSymm) (.eqRefl _)
  · ipra_step [ih,_hi] with [hq] using [subst_value,subst_weightedVector]
    ipra_scope i sh Δ shifting [q,F,x,z]
    ipra_rw [weighted_vector_succ w f q' F' i x' hq] using [subst_value]
    refine (value_add _ _ _ _ _ hq).eqTrans ?_
    refine (rem_add_congr (Common.pos_of_one_le hq) ih (value_scale _ _ _ _ _ hq)).eqTrans ?_
    exact congrAp2 remF ((congrAdd (.eqRefl _) (term_at w f _ _ _ _).eqSymm).eqTrans
      (sum_succ' _ _ _).eqSymm) (.eqRefl _)

#print axioms value_add
#print axioms value_scale
#print axioms term_at
#print axioms value_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
