import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitActionInvariance
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NegativePower
import IPRADerivations.Foundations.PermutationIncidenceExchange

/-! # Two orientations of a table on reduced residues

Pull a table M back by multiplication by −p. If M is invariant
under multiplication by p², then every −p^(2i+1) exchanges M
with this one pullback. The equalities include any data carried
by nonzero entries of the tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ModularArithmetic

theorem even_power_square (p i : PTm n) :
    Γ ⊢[PRAAx] pw (p*p) i ≐ pw p (two*i) :=
  (congrAp2 powF (.eqRefl i) (Common.pw_two p).eqSymm).eqTrans (pw_pow p two i)

theorem even_times_negative (p D i : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] rem (pw (p*p) i * negativePower p D one) D ≐
      rem (negativePower p D (succ (two*i))) D := by
  have pos := Common.pos_of_one_le hD
  unfold negativePower
  refine Prf.eqTrans ?_ (Division.rem_idempotent pos).eqSymm
  refine (Division.rem_mul_congr_all (.eqRefl _) (Division.rem_idempotent pos)).eqTrans
    (rem_of_eq ?_)
  ipra_rw [even_power_square,Common.pw_one,pw_succ]
  ipra_ring

theorem negative_times_odd (p D i : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] rem (negativePower p D one * negativePower p D (succ (two*i))) D ≐
      rem (pw (p*p) (succ i)) D := by
  have pos := Common.pos_of_one_le hD
  let u := monus D one
  have e : Γ ⊢[PRAAx] u * pw p one * (u * pw p (succ (two*i))) ≐
      u*u * pw (p*p) (succ i) := by
    ipra_rw [Common.pw_one,pw_succ p (two*i),pw_succ (p*p) i,even_power_square]
    ipra_ring
  refine (Division.rem_mul_congr_all (Division.rem_idempotent pos)
    (Division.rem_idempotent pos)).eqTrans ((rem_of_eq e).eqTrans ?_)
  exact (Division.rem_mul_congr_all (reflected_square D pos) (.eqRefl _)).eqTrans
    (rem_of_eq (one_mul _))

#print axioms even_power_square
#print axioms even_times_negative
#print axioms negative_times_odd

end ModularArithmetic

namespace ReducedResidues

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.PermutationIncidence (exchanges)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_left)
open ModularArithmetic (negativePower subst_negativePower negative_product even_times_negative negative_times_odd)
open Totient (phi)

private def oppositeBody : PTm 2 := entry (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def oppositeCodes (p D M : PTm n) :=
  sequence oppositeBody (phi D) (pairT M (unitAction D (negativePower p D one)))
ipra_subst oppositeCodes [subst_sequence,subst_unitAction,subst_negativePower,phi,subst_ap2]

theorem opposite_codes_at (p D M s : PTm n) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] entry (oppositeCodes p D M) s ≐
      entry M (entry (unitAction D (negativePower p D one)) s) := by
  refine (sequence_decode oppositeBody hs).eqTrans ?_
  ipra_eval [oppositeBody,subst_entry]

theorem odd_exchange_at {p D M s : PTm n} (i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (fixed : Γ ⊢[PRAAx] invariantUnder D (p*p) M) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let t := entry (unitAction D (negativePower p D (succ (two*i)))) s
    Γ ⊢[PRAAx] entry M t ≐ entry (oppositeCodes p D M) s ⋏
      entry (oppositeCodes p D M) t ≐ entry M s := by
  intro t
  have sq := coprime_mul_left cop cop
  have first := unit_action_label D _ _ s hD (negative_product p D one hD cop) hs
  have odd := unit_action_label D _ _ s hD (negative_product p D (succ (two*i)) hD cop) hs
  have fwd := unit_action_compose hD hs first (even_times_negative p D i hD)
  have back := unit_action_compose hD hs odd (negative_times_odd p D i hD)
  exact .andI
    ((entry_congr (.eqRefl M) fwd.eqSymm).eqTrans
      ((invariant_power i hD sq fixed first.andE₁).eqTrans (opposite_codes_at p D M s hs).eqSymm))
    ((opposite_codes_at p D M t odd.andE₁).eqTrans
      ((entry_congr (.eqRefl M) back).eqTrans (invariant_power (succ i) hD sq fixed hs)))

theorem odd_exchange {p D M : PTm n} (i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (fixed : Γ ⊢[PRAAx] invariantUnder D (p*p) M) :
    Γ ⊢[PRAAx] exchanges (unitAction D (negativePower p D (succ (two*i))))
      M (oppositeCodes p D M) (phi D) := by
  unfold exchanges
  ipra_enter [hs] with [hD,fixed] using [subst_entry,subst_oppositeCodes,subst_invariantUnder,
    subst_negativePower,subst_unitAction,phi,subst_ap2]
  ipra_scope s sh Δ shifting [i]
  exact odd_exchange_at i' hD (ReducedResidues.shift_coprime cop).wk fixed hs

#print axioms opposite_codes_at
#print axioms odd_exchange_at
#print axioms odd_exchange

end ReducedResidues
end LeanProofs.IPRA.AnalyticNumberTheory
