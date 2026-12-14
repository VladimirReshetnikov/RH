import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFormInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShrinkWeights

/-! # Project individual form equations from a wider coefficient field

The source equations can be evaluated at width F before projecting to I.
Projection acts on the completed series, so the polynomial defining the
wider field needs no compatibility with multiplication at width I. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shrinkInput (q D p I F P T d L E Λ r M h A : PTm n) :=
  let N := wordLength d L
  jetSupport wordMask (pairT d L) q D N A ⋏
    jetVanish q D N A (FiniteSeries.wordBlock d L * two) ⋏
    (projectJet p I N A ≐ projectJet p I N
      (gapSeries p F P T N (networkForm p F P T d L M h) E Λ r d))
ipra_subst shrinkInput [subst_jetSupport,subst_jetVanish,subst_projectJet,subst_gapSeries,
  subst_wordLength,subst_wordBlock,subst_networkForm]

def shrinkInputs (f : PTm 2) (q D p I F P T d L E Λ r M H x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    shrinkInput (Syn.shift q) (Syn.shift D) (Syn.shift p) (Syn.shift I) (Syn.shift F)
      (Syn.shift P) (Syn.shift T) (Syn.shift d) (Syn.shift L) (Syn.shift E) (Syn.shift Λ)
      (Syn.shift r) (Syn.shift M) (var 0) (inst2 f (var 0) (Syn.shift x)))
ipra_subst shrinkInputs [subst_shrinkInput,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem project_shrink_sum (f : PTm 2) (q D p I R S U V F P T d L E Λ r M W H x : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (hF : Γ ⊢[PRAAx] le I F)
    (inputs : Γ ⊢[PRAAx] shrinkInputs f q D p I F P T d L E Λ r M H x) :
    let N := wordLength d L
    let A := weightedSum f q D N H W x
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q D N A ⋏
      jetVanish q D N A (FiniteSeries.wordBlock d L * two) ⋏
      (jetAdd q D N (jetZero q D N) A ≐ A) ⋏
      (projectJet p I N A ≐ projectJet p I N
        (gapFamily p F P T N L M (variableTable p F d L) E Λ r d W H)) := by
  intro N A
  unfold shrinkInputs at inputs
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,hd,_,hD,_,_,_,_,_⟩
  have pos := le_trans Common.one_le_two hp
  have big := le_trans Common.one_le_two hq
  refine Prf.andI (weighted_sum_support wordMask f (pairT d L) q D N H W x ?_) ?_
  · unfold N
    ipra_enter [hh] using [subst_wordLength]
    exact (inputs.allOpen.wk.impE hh).andE₁
  refine Prf.andI (weighted_sum_vanish f q D N H W x (FiniteSeries.wordBlock d L * two) ?_) ?_
  · unfold N
    ipra_enter [hh] using [subst_wordLength,subst_wordBlock]
    exact (inputs.allOpen.wk.impE hh).andE₂.andE₁
  refine Prf.andI (weighted_sum_normalized f q D N H W x big) ?_
  refine project_weighted_match f formSeriesBody p I q D p F N H W x
    (FiniteSeries.familyData p F P T N L M (variableTable p F d L) E Λ r d)
    pos big pos hd (dvd_self' (Common.pos_of_one_le pos)) hD hF ?_
  unfold N
  ipra_enter [hh] using [FiniteSeries.subst_familyData,subst_variableTable,subst_wordLength]
  exact (inputs.allOpen.wk.impE hh).andE₂.andE₂.eqTrans
    (jet_map_congr _ _ _ (form_series_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)

#print axioms project_shrink_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
