import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldAllowed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitTupleSingle

/-! # The exact primitive count after the one-place label filter -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
namespace Bessel
ipra_subst rootData [WordField.subst_size,WordField.subst_args,WordField.subst_maximal,
  HeckeColengthIrreducibleSearch.subst_firstMonicIrreducibleWord]
end Bessel

namespace Labels.Primitive
open Bessel (rootData subst_rootData)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (included sel sel_spec eqK_ne)
open WordField (evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p r M i : PTm n}

theorem included_at_one (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (succ r)) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] included (rootTest evaluation) accept (rootData p (succ r))
      (Labels.data p r M) (pw p (succ r)) := by
  unfold included
  ipra_enter [hw,hit] with [hp,hd,hm] using [Fermat.subst_prime,subst_rootData,Labels.subst_data,subst_inst2]
  apply eqK_ne (listed products) zero
  simpa only [allowed,inst2,PTm.subst_zero] using allowed_of_selected hp hd hm (.andI hw hit)

theorem single_count (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (succ r)) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] goodCount (rootTest evaluation) p r M one (rootData p (succ r)) ≐
      selectedCount p (succ r) :=
  Tuples.good_one (included_at_one hp hd hm)

theorem single_count_totient (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (succ r)) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] goodCount (rootTest evaluation) p r M one (rootData p (succ r)) ≐
      quo (Totient.phi (WordField.size p (succ r))) (succ r) :=
  (single_count hp hd hm).eqTrans (census_at hp (le_trans Common.one_le_two hd)).andE₂

theorem single_word (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (succ r)) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] lt i (selectedCount p (succ r))) :
    let T := rootTest evaluation
    let z := rootData p (succ r)
    let a := Tuples.params (pw p (succ r)) (Labels.data p r M) z
    Γ ⊢[PRAAx] Tuples.value accept a (Green.tuple T one a i) zero ≐
      sel T i (pw p (succ r)) z :=
  Tuples.sel_one (included_at_one hp hd hm) hi

#print axioms single_count_totient
#print axioms single_word

end Labels.Primitive
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
