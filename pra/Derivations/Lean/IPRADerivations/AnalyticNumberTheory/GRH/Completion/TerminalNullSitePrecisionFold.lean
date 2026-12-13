import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePrecisionProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadFold

/-! Pass agreement to a product of variable length, with separate degree bounds for each factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open TerminalJetResidueProducts (equalResidues subst_equalResidues)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open private sum_prefix_le from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiFillingSplits

def stable (q F d A B : PTm n) := low F A d ⋏ same q F A B
ipra_subst stable [subst_low,subst_same]

theorem stable_mul (p k F S H K A B X Y d e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hkH : Γ ⊢[PRAAx] le k (succ H)) (hkK : Γ ⊢[PRAAx] le k (succ K))
    (room : Γ ⊢[PRAAx] lt (d+e) F) (ha : Γ ⊢[PRAAx] stable (pw p k) F d A X)
    (hb : Γ ⊢[PRAAx] stable (pw p k) F e B Y) :
    Γ ⊢[PRAAx] stable (pw p k) F (d+e) (liftMul p F S H A B) (liftMul p F S K X Y) :=
  .andI (degree_mul _ _ _ _ _ _ _ _ hp ha.andE₁ hb.andE₁ room)
    (same_mul _ _ _ _ _ _ _ _ _ _ _ _ hp hkH hkK ha.andE₁ hb.andE₁ ha.andE₂ hb.andE₂ room)

theorem stable_fold (f g w : PTm 2) (p k F S H K N x y t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hkH : Γ ⊢[PRAAx] le k (succ H)) (hkK : Γ ⊢[PRAAx] le k (succ K))
    (room : Γ ⊢[PRAAx] lt (ap2 (sumF w) N t) F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      stable (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F) (inst2 w (var 0) (Syn.shift t))
        (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] stable (pw p k) F (ap2 (sumF w) N t)
      (liftedProduct f p F S H N x) (liftedProduct g p F S K N y) := by
  have hF := le_trans (Common.one_le_succ _) room
  ipra_induct_upto N using [subst_stable,subst_liftedProduct]
  · ipra_rw [sum_zero,ReplaySource.initial f,ReplaySource.initial g,
      lift_unit_monomial p F S H hp hF,lift_unit_monomial p F S K hp hF] using [subst_stable]
    exact .andI (degree_basis _ _) (.eqRefl _)
  · ipra_step [ih,hi] with [hp,hkH,hkK,room] using [subst_stable,subst_liftedProduct,subst_prime]
    ipra_scope i sh Δ shifting [p,k,F,S,H,K,N,x,y,t]
    have fit := lt_of_le_of_lt (sum_prefix_le w (succ i) N' t' hi) room
    ipra_rw [sum_succ' w] at fit
    ipra_rw [sum_succ' w,ReplaySource.advance f,ReplaySource.advance g] using [subst_stable]
    exact stable_mul _ _ _ _ _ _ _ _ _ _ _ _ hp hkH hkK fit ih (h.allOpen.wk.wk.impE hi)

#print axioms stable_mul
#print axioms stable_fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
