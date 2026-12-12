import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedProducer

/-! A single finite Archimedean test for the corrected producer.
The four rational budgets cover the selected squared covolume, one
auxiliary squared length, and the two global multipliers. The explicit
price keeps their original multiplicities. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalL1 (nonnegative_of_representation)
open RationalArithmetic (order_of_representations)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalRepresentations (represents_multiply)
open TerminalCrossScalar (shaped)
open TerminalHadamardScalar (rational_power_representation)
open TerminalLocalHeight (Budget)
open TerminalOriginalPrimeExponent (SourceData)

namespace TerminalGramProducer

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ratio (A B : PTm n) := normalize (ZT.ofNat A) B
def amount (k r A C : PTm n) := A*pw C (monus k r)

theorem price (k r A B C E : PTm n) (hb : Γ ⊢[PRAAx] le one B) (he : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] TerminalGramObservations.price k r (ratio A B) (ratio C E) (amount k r A C) (amount k r B E) := by
  let u := monus k r
  have h := represents_multiply _ _ _ _ _ _
    (normalize_preserves_value (ZT.ofNat A) B hb)
    (rational_power_representation (ratio C E) C E u (normalize_preserves_value _ _ he))
  have pos := Common.one_le_mul _ _ hb (pw_one_le he u)
  refine order_of_representations _ _ _ _ _ _ h (normalize_preserves_value _ _ pos) pos pos ?_
  unfold amount
  ipra_zle sl (le_refl r)

structure Rates where
  selectedNum : PTm 1
  selectedDen : PTm 1
  shortNum : PTm 1
  shortDen : PTm 1
  gammaNum : PTm 1
  gammaDen : PTm 1
  volumeNum : PTm 1
  volumeDen : PTm 1

namespace Rates

variable (z : Rates)

def positive :=
  le one z.selectedDen ⋏ le one z.shortDen ⋏ le one z.gammaDen ⋏ le one z.volumeDen

def gramNum (k r : PTm 1) := amount k r z.selectedNum z.shortNum
def gramDen (k r : PTm 1) := amount k r z.selectedDen z.shortDen
def numerator (k r : PTm 1) := z.gramNum k r*pw z.gammaNum (monus k r)*z.volumeNum
def denominator (k r : PTm 1) := z.gramDen k r*pw z.gammaDen (monus k r)*z.volumeDen

end Rates
end TerminalGramProducer

namespace TerminalCorrectedProducer.Input

open TerminalGramProducer (Rates ratio price)

variable {Γ : List (Fm PTm 1)} (a : Input) (r : PTm 1) (s : SourceData) (b : Budget) (D : PTm 1)

def affordable (z : Rates) :=
  let k := a.field.columnCount
  le (z.numerator k r*a.bottom r b D) (a.top r b D*z.denominator k r)

def samples (z : Rates) (W K J : PTm 1) :=
  let f := a.field
  let k := f.columnCount
  f.gramTests r W (ratio z.selectedNum z.selectedDen) (ratio z.shortNum z.shortDen)
    (z.gramNum k r) (z.gramDen k r) ⋏
  f.samples f.G W z.gammaNum z.gammaDen K ⋏ f.samples f.Z W z.volumeNum z.volumeDen J

theorem completed (z : Rates) (H W K J : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.field.degree) (hh : Γ ⊢[PRAAx] le one a.field.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.field.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (unit : Γ ⊢[PRAAx] a.field.unitTest (a.field.H r) H)
    (sep : Γ ⊢[PRAAx] a.field.separable W)
    (pos : Γ ⊢[PRAAx] z.positive) (pay : Γ ⊢[PRAAx] a.affordable r b D z)
    (bounds : Γ ⊢[PRAAx] a.samples r z W K J) (places : Γ ⊢[PRAAx] a.finite r s) :
    Γ ⊢[PRAAx] (a.data r s b D).sizes r := by
  let f := a.field
  let k := f.columnCount
  unfold Rates.positive at pos
  ipra_rcases pos as ⟨hb,he,hg,hz⟩
  have hv := Common.one_le_mul _ _ hb (pw_one_le he (monus k r))
  have hs := nonnegative_of_representation (ratio z.shortNum z.shortDen) _ _ he
    (normalize_preserves_value (ZT.ofNat z.shortNum) z.shortDen he)
  have gram := f.aggregate r W _ _ (z.gramNum k r) (z.gramDen k r) hm hh hr hs hv sep
    (price k r z.selectedNum z.selectedDen z.shortNum z.shortDen hb he) bounds.andE₁
  have gamma := f.estimated f.G W z.gammaNum z.gammaDen K hm (shaped _ _) hg sep bounds.andE₂.andE₁
  have volume := f.estimated f.Z W z.volumeNum z.volumeDen J hm (shaped _ _) hz sep bounds.andE₂.andE₂
  exact a.separate r s b D H _ _ _ _ _ _ hm hD unit hv hg hz gram gamma volume pay places

#print axioms completed

end TerminalCorrectedProducer.Input
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
