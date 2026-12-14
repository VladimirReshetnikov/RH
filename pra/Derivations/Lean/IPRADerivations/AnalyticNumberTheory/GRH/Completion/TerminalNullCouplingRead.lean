import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDecode

/-! Read the label and the exact coefficient of every sparse term of the full coupling. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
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

theorem coupled_read_at (p F S H M d N Q b m T k s r j l : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N)) (hl : Γ ⊢[PRAAx] lt l F) :
    let P := coupledSeries p F S H M d N Q b m T k
    let v := (s*b+r)*pw (succ d) N+j
    Γ ⊢[PRAAx] exponent P v ≐ j ⋏ entry (vector P v) l ≐
      pairedCoefficient p F S H M d N b m s (entry T s) r k j l := by
  intro P v
  have eq := coupled_term p F S H M d N Q b m T k s r j hs hr hj
  exact .andI ((congrFst eq).eqTrans (paired_exponent _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj))
    ((entry_congr (congrSnd eq) (.eqRefl _)).eqTrans
      (paired_coordinate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj hl))

theorem coupled_read (p F S H M d N Q b m T k u l : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (count (coupledSeries p F S H M d N Q b m T k))) (hl : Γ ⊢[PRAAx] lt l F) :
    let P := coupledSeries p F S H M d N Q b m T k
    let W := pw (succ d) N
    let s := indexSite b W u
    let r := indexRow b W u
    let j := indexLabel W u
    Γ ⊢[PRAAx] lt s Q ⋏ lt r b ⋏ lt j W ⋏ exponent P u ≐ j ⋏ entry (vector P u) l ≐
      pairedCoefficient p F S H M d N b m s (entry T s) r k j l := by
  intro P W s r j
  have out := address_split Q b W u (lt_congr (.eqRefl _) (coupled_count p F S H M d N Q b m T k) hu)
  have hs := out.andE₁
  have hr := out.andE₂.andE₁
  have hj := out.andE₂.andE₂.andE₁
  have loc := out.andE₂.andE₂.andE₂
  have e := coupled_read_at p F S H M d N Q b m T k s r j l hs hr hj hl
  have read := entry_congr (.eqRefl (sndT P)) loc.eqSymm
  exact .andI hs (.andI hr (.andI hj (.andI ((congrFst read).eqTrans e.andE₁)
    ((entry_congr (congrSnd read) (.eqRefl _)).eqTrans e.andE₂))))

#print axioms coupled_read_at
#print axioms coupled_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
