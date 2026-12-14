import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaNetworkResolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectWeights
import IPRADerivations.Algebra.FiniteSeries.WeightedSupport

/-! Lift the projected equations for individual high-precision exponents to their sum.

The witness tables are supplied independently for the different
linear forms. The support and the two initial zeros are only required
for the supplied terms, before any multiplication by a multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def formInput (q D p I P T d L E Λ r M h A : PTm n) :=
  let N := wordLength d L
  jetSupport wordMask (pairT d L) q D N A ⋏
    jetVanish q D N A (FiniteSeries.wordBlock d L * two) ⋏
    (projectJet p I N A ≐ gapSeries p I P T N (networkForm p I P T d L M h) E Λ r d)
ipra_subst formInput [subst_jetSupport,subst_jetVanish,subst_projectJet,subst_gapSeries,
  subst_wordLength,subst_wordBlock,subst_networkForm]

def formInputs (f : PTm 2) (q D p I P T d L E Λ r M H x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    formInput (Syn.shift q) (Syn.shift D) (Syn.shift p) (Syn.shift I) (Syn.shift P) (Syn.shift T)
      (Syn.shift d) (Syn.shift L) (Syn.shift E) (Syn.shift Λ) (Syn.shift r) (Syn.shift M)
      (var 0) (inst2 f (var 0) (Syn.shift x)))
ipra_subst formInputs [subst_formInput,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem project_form_sum (f : PTm 2) (q D p I R S U V P T d L E Λ r M W H x : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (inputs : Γ ⊢[PRAAx] formInputs f q D p I P T d L E Λ r M H x) :
    let N := wordLength d L
    let A := weightedSum f q D N H W x
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q D N A ⋏
      jetVanish q D N A (FiniteSeries.wordBlock d L * two) ⋏
      (jetAdd q D N (jetZero q D N) A ≐ A) ⋏
      (projectJet p I N A ≐ gapFamily p I P T N L M (variableTable p I d L) E Λ r d W H) := by
  intro N A
  unfold formInputs at inputs
  have pos := le_trans Common.one_le_two packet.andE₂.andE₁
  refine Prf.andI (weighted_sum_support wordMask f (pairT d L) q D N H W x ?_) ?_
  · unfold N
    ipra_enter [hh] using [subst_wordLength]
    exact (inputs.allOpen.wk.impE hh).andE₁
  refine Prf.andI (weighted_sum_vanish f q D N H W x (FiniteSeries.wordBlock d L * two) ?_) ?_
  · unfold N
    ipra_enter [hh] using [subst_wordLength,subst_wordBlock]
    exact (inputs.allOpen.wk.impE hh).andE₂.andE₁
  refine Prf.andI (weighted_sum_normalized f q D N H W x pos) ?_
  refine project_weighted f formSeriesBody q p D I R S U V N H W x
    (FiniteSeries.familyData p I P T N L M (variableTable p I d L) E Λ r d) packet ?_
  unfold N
  ipra_enter [hh] using [FiniteSeries.subst_familyData,subst_variableTable,subst_wordLength]
  exact (inputs.allOpen.wk.impE hh).andE₂.andE₂.eqTrans
    (form_series_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm

#print axioms project_form_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
