import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFourFactors
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePairings

/-! # Nonvanishing for a ratio from the two indexed tests

Read the norm and pairing conditions at the same factor and prime.
The integer prefactor is encoded by its predecessor. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero subst_nonzero)
open LeanProofs.IPRA.Foundations.SubstitutionRetraction (paired coordinates)
open Fermat (subst_prime)
open private unshift from IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSpecialization

variable {Γ : List (Fm PTm 1)} {s : Scale} {t u f : PTm 2} {A : Projection 2}
  {m q d g S : PTm 1}

theorem ratio_guards (a : PTm 2) (norm : indexed Γ m ⊢[PRAAx] clearedValues s.index t q)
    (tests : indexed Γ m ⊢[PRAAx] pairedTests s.index A u f d g S) :
    Γ ⊢[PRAAx] ratioGuards (succ a) t u m s.N := by
  refine .allI (.impI ?_)
  apply paired.mp
  rw [Fm.subst_all,Fm.subst_imp,subst_lt,Fm.subst_imp,subst_prime]
  have eq : Syn.subst (Syn.up coordinates) (Syn.shift (Syn.shift s.N)) =
      Syn.shift s.index.N := by
    change _ = Syn.shift (atIndex s.N)
    rw [← unshift,Syn.shift_subst,Syn.subst_shift]
    rfl
  have fst : Syn.up coordinates 1 = fstT (var 1) := by
    change Syn.shift (fstT (var 0 : PTm 1)) = _
    rw [Syn.shift,subst_fstT,Syn.subst_var]
    rfl
  have snd : Syn.up coordinates 2 = sndT (var 1) := by
    change Syn.shift (sndT (var 0 : PTm 1)) = _
    rw [Syn.shift,subst_sndT,Syn.subst_var]
    rfl
  rw [eq]
  simp only [Fm.subst_and,subst_le,one,PTm.subst_succ,PTm.subst_zero,subst_nonzero,subst_inst2,
    subst_pairT,Syn.subst_var,fst,snd,show Syn.up coordinates 0 = var 0 from rfl]
  refine .allI (.impI (.impI ?_))
  have pos := ((norm.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0).andE₁
  have ref := ((tests.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0).andE₁
  exact .andI (Common.one_le_succ _) (.andI pos ref)

#print axioms ratio_guards

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
