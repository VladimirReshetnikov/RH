import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectorEquation

/-! Encode a vector solution by residue words. The projected scalars satisfy the required bound automatically. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

/-- One residue word per term, in base p^d and of width F. Higher
digits of the supplied codes need not be constrained. -/
def unpack (p d F : PTm 1) : SourcePlan :=
  {s with scalar := residueWordVector (pw (Syn.shift p) (Syn.shift d)) (Syn.shift F) s.scalar}

theorem projected_small {Δ : List (Fm PTm 1)} (d F : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hF : Δ ⊢[PRAAx] lt zero F) :
    Δ ⊢[PRAAx] (s.unpack a.p d F).projected.small a.p d := by
  ipra_enter [_ht] with [hp,hF] using [subst_prime]
  refine lt_congr (residue_word_vector_at _ _ _ _ hF).eqSymm (.eqRefl _) ?_
  exact rem_lt _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)

theorem projected_fits {Δ : List (Fm PTm 1)} (b d F : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (ok : Δ ⊢[PRAAx] s.natural.fits a b d) :
    Δ ⊢[PRAAx] (s.unpack a.p d F).projected.natural.fits a b d := by
  ipra_enter [ht] with [hp] using [subst_prime]
  have h := ok.allOpen.wk.impE ht
  exact .andI h.andE₁ (.andI (VectorJet.nat_integral _ _ hp) h.andE₂.andE₂)

end SourcePlan

#print axioms SourcePlan.projected_small
#print axioms SourcePlan.projected_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
