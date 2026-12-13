import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAdvance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedHeight

/-! Use the actual signed table with rational observation rates. The corrected payments and the logarithmic bound on a single rational rate give the requested reading at its field-degree power. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength)
open TerminalCorrectedHeight (Data Price)
open TerminalCorrectedPrice (at_extended)
open TerminalPlacePrice (mesh)
open TerminalRateCeiling (under fits)
open TerminalRateReading (reading_of_rates)
open TerminalSignedHeight (reading)

variable {Γ : List (Fm PTm 1)}

def extra (a : Data) (r : PTm 1) := binaryLength (mesh (a.table r) a.cutoff a.degree a.denominator)

theorem read (a : Data) (r A B : PTm 1) (goal : ZT 1) (p : Price)
    (h : Γ ⊢[PRAAx] a.guards) (s : Γ ⊢[PRAAx] a.source)
    (payments : Γ ⊢[PRAAx] a.payments r goal p)
    (bound : Γ ⊢[PRAAx] under A B a.denominator a.exponent) :
    Γ ⊢[PRAAx] reading (a.table r) a.cutoff a.scale a.degree (pw A a.degree) (pw B a.degree)
      a.denominator (extra a r) goal := by
  dsimp only [Data.guards,Data.source,Data.payments] at h s payments
  ipra_rcases h as ⟨hm,hs,hd⟩
  ipra_rcases s as ⟨hf,hq,hx,hn,hb,div,hp⟩
  ipra_rcases payments as ⟨hM,hL,funded,hJ,loss,gain,pay,finite⟩
  have balance := at_extended a.weights a.correction r a.extent a.cutoff a.scale a.degree a.denominator
    p.divisor p.mesh p.horizon a.exponent a.debit goal p.gain hs hm hd (le_add_right _ _)
    (le_add_left _ _) hM hL funded hf hq hx hn hb div hp hJ loss gain pay finite
  have cap := fits _ _ _ _ hd bound
  exact (reading_of_rates (a.table r) a.cutoff a.scale a.degree a.denominator A B a.exponent goal
    hd bound.andE₁ (le_congr (.eqRefl _) (mul_comm _ _) cap) balance).andE₂

#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
