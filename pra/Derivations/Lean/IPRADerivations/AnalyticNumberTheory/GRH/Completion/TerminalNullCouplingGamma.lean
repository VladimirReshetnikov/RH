import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRouteSum

/-! The polynomial formed from the paired coefficients evaluates to the original coupling on the linear assignment, in all lift coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gammaBodyAt : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  let p := fstT (fstT u)
  let H := sndT (sndT u)
  rem (originGamma p (sndT (fstT u)) (fstT (sndT u)) H (fstT v) (sndT (sndT w))
    (fstT (sndT v)) (sndT (sndT v)) (fstT w) (fstT (sndT w)) (var 0)) (pw p (succ H))

def gammaValue (p F S H X Q b m T k : PTm n) :=
  sequence gammaBodyAt F (sourceRowsData p F S H X b m T k Q)
ipra_subst gammaValue [subst_sequence,subst_sourceRowsData]

theorem gamma_value_at (p F S H X Q b m T k l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (gammaValue p F S H X Q b m T k) l ≐ rem (originGamma p F S H X Q b m T k l) (pw p (succ H)) := by
  refine (sequence_decode gammaBodyAt hl).eqTrans ?_
  ipra_eval [gammaBodyAt,sourceRowsData,subst_originGamma]

theorem eval_coupling (p F S H M d N Q b m T k B z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] siteMap T B Q) (hk : Γ ⊢[PRAAx] lt k d) :
    let q := pw p (succ H)
    let X := assignment q F M d N z (volume Q b m)
    Γ ⊢[PRAAx] eval q F (coupledSeries p F S H M d N Q b m T k) z ≐ gammaValue p F S H X Q b m T k := by
  dsimp only
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,perm,hk] using
    [subst_prime,subst_siteMap,subst_gammaValue,subst_eval,subst_coupledSeries,subst_volume,
      subst_assignment,pw]
  ipra_scope l sh Δ shifting [p,F,S,H,M,d,N,Q,b,m,T,k,B,z]
  refine (evaluate_rows p' F' S' H' M' d' N' Q' b' m' T' k' B' z' l hp hl perm hk).eqTrans ?_
  exact (congrAp2 remF (origin_gamma_rows _ _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)).eqTrans
    (gamma_value_at _ _ _ _ _ _ _ _ _ _ _ hl).eqSymm

#print axioms gamma_value_at
#print axioms eval_coupling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
