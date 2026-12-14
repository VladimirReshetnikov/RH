import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDenseSeries

/-! Index the paired polynomials by site and row, with the partner taken from a fixed table. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fibreInput (p F S H M d N b m T k : PTm n) :=
  pairT (pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT M d) (pairT N b))) (pairT m (pairT T k))
ipra_subst fibreInput

def fibreBody : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let w := sndT (var 1)
  let b := sndT (sndT v)
  let s := quo (var 0) b
  let r := rem (var 0) b
  pairedSeries (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (fstT v)) (sndT (fstT v)) (fstT (sndT v)) b (fstT w) s
    (entry (fstT (sndT w)) s) r (sndT (sndT w))

theorem fibre_at (p F S H M d N b m T k i : PTm n) :
    Γ ⊢[PRAAx] inst2 fibreBody i (fibreInput p F S H M d N b m T k) ≐
      pairedSeries p F S H M d N b m (quo i b) (entry T (quo i b)) (rem i b) k := by
  ipra_eval [fibreBody,fibreInput,subst_pairedSeries,subst_entry,quo,rem,subst_ap2]

theorem fibre_row (p F S H M d N b m T k s r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] inst2 fibreBody (s*b+r) (fibreInput p F S H M d N b m T k) ≐
      pairedSeries p F S H M d N b m s (entry T s) r k := by
  have x := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hr))
    (congrAdd (mul_comm s b) (.eqRefl r)) hr
  refine (fibre_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [x.andE₁,x.andE₂] using [subst_pairedSeries,subst_entry]

#print axioms fibre_at
#print axioms fibre_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
