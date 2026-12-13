import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateSite

/-! The actual lifted raw product factors through the table of local replay products, before any coordinate is read. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr product_fold_congr_bounded)
open Primes (prime)
open Fermat (subst_prime)
open MinorAxis (sField vField subst_sField subst_vField)
open MinorSite (count subst_count)
open MinorSource (width width_zero width_succ sites sites_succ targets targets_succ
  subst_width subst_sites subst_targets join subst_join join_left join_right)
open ReplaySource (rawProduct subst_rawProduct rawData subst_rawData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem regroup (p F S H U x N m T D Q k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hk : Γ ⊢[PRAAx] le k Q) :
    Γ ⊢[PRAAx] bandProduct p F S H (rawSites p F S H U x N m T D Q) k ≐
      rawPrefix p F S H U x N m T D k := by
  ipra_induct_upto k using [subst_bandProduct,subst_rawPrefix,subst_rawSites]
  · exact (ReplaySource.initial _ _ _ _ _ _).eqTrans (raw_prefix_zero _ _ _ _ _ _ _ _ _ _).eqSymm
  · ipra_step [ih,hs] with [hp,hF,hk] using [subst_prime,subst_bandProduct,subst_rawPrefix,
      subst_rawSites]
    refine (band_product_succ _ _ _ _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ (raw_prefix_succ _ _ _ _ _ _ _ _ _ _ _ hp hF).eqSymm
    exact product_congr _ _ _ ih (raw_sites_at _ _ _ _ _ _ _ _ _ _ _ _ (lt_of_lt_of_le hs hk))

variable (a : FamilyNetwork n)

def siteVectors (H T b x : PTm n) :=
  rawSites a.p a.degree a.S H a.directions x b a.m T a.records a.Q

theorem replay_product (H T b x : PTm n) (hp : Γ ⊢[PRAAx] prime a.p) :
    Γ ⊢[PRAAx] bandProduct a.p a.degree a.S H (siteVectors a H T b x) a.Q ≐
      ReplaySource.rawValue a H T b x :=
  regroup a.p a.degree a.S H a.directions x b a.m T a.records a.Q a.Q hp (a.positive hp)
    (le_refl _)

#print axioms regroup
#print axioms replay_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
