import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceWords
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFrequencyBinders

/-! For any list of exact-degree terms the computed multiplicities satisfy the source polynomial identity at all assignments. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume degreeWord subst_degreeWord)
open TerminalFillingKronecker (labelRange subst_labelRange)
open RationalDeterminantPrimeIntegral (integral subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

/-- The same list works at every lift precision and for every assignment. -/
def words (b d : PTm 1) :=
  sourceWords (ReplayLinear.extend a) (Syn.shift b) (Syn.shift d)
    s.edges s.powers s.length s.prefactor

def terms (b d : PTm 1) := s.assemble (s.words a b d)

theorem evaluates {Δ : List (Fm PTm 1)} (H b d J : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (perm : Δ ⊢[PRAAx] a.permutation)
    (wide : Δ ⊢[PRAAx] le (sourceWidth a b d) J)
    (ok : Δ ⊢[PRAAx] s.fits a b d) :
    Δ ⊢[PRAAx] (s.terms a b d).evaluates a H b d J := by
  unfold sourceWidth at wide
  ipra_enter [ht] with [hp,perm,wide] using [subst_prime,FamilyNetwork.permutation,subst_routes,subst_volume,pw]
  have h := ok.allOpen.wk.impE ht
  have ha := h.andE₁
  have hd := h.andE₂.andE₂.andE₁
  have w := h.andE₂.andE₂.andE₂
  ipra_enter with [hp,perm,wide,ha,hd,w] using [subst_prime,subst_routes,subst_labelRange,
    subst_couplingTotal,subst_chosenExponents,subst_degreeWord,subst_volume,pw]
  let v := ReplayLinear.extend (ReplayLinear.extend a)
  let sh := fun t : PTm 1 => Syn.shift (Syn.shift t)
  have e := source_words v (sh H) (sh b) (sh d) (Syn.shift s.edges) (Syn.shift s.powers)
    (Syn.shift s.length) (Syn.shift s.prefactor) (Syn.shift s.degree) (var 0) hp perm ha hd w
  refine Prf.eqTrans ?_ e.andE₂
  have read := read_frequencies_under_binders
    (Δ := lt (var 1) (sh s.size) :: Δ.map (Fm.shift ∘ Fm.shift))
    a.p a.degree a.S H d (volume a.Q b a.m) J (s.words a b d)
  simp only [words,Syn.shift,subst_sourceWords,subst_volume,subst_network_degree] at read
  exact read wide e.andE₁

end SourcePlan

#print axioms SourcePlan.evaluates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
