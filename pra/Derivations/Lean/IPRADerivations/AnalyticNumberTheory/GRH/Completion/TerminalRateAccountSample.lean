import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountFees
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSignedFrame

/-! Produce the reading on the sample's actual local table. Both the constant rate factors and the repeated factors were chosen at the original column count. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalCorrectedHeight (Price)
open TerminalCorrectedPrice (demandAt)
open TerminalLocalHeight (Chart Budget)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateBudget (padded)
open TerminalRateExactFees (Arch budget paid)
open TerminalRateSchedule (funded)
open TerminalSourceMeshPrice (check)
open TerminalTraceGram (Data)
open TerminalLatticeSample (fixed localProducer rateReading)
open TerminalRateBudget (at_columns)

variable {Γ : List (Fm PTm 1)}

variable (d : Data 1) (L r : PTm 1) (s : SourceData) (P τ h k : PTm 1) (g w : PTm 2)

def chart := (localProducer s P τ h k r (fixed d L r) g w).chart r

def precision (z : Chart) (s : SourceData) (r D : PTm 1) :=
  GaussianRootSchedule.binaryLength (TerminalPlacePrice.mesh
    (TerminalLatticeSample.signedTable z s r) (TerminalLatticeSample.signedCutoff z s) z.degree D)

theorem sample (a : Arch) (D : PTm 1) (goal : ZT 1) (p : Price)
    (hm : Γ ⊢[PRAAx] le one d.degree) (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one D) :
    let z := chart d L r s P τ h k g w
    let b := bill z s a D p
    (Γ ⊢[PRAAx] (z.height s b D).source) →
    (Γ ⊢[PRAAx] funded s (demand z s r D) (z.extent s) p) →
    (Γ ⊢[PRAAx] check s r D one p.divisor p.mesh p.horizon (b.total z.auxiliary) goal p.gain) →
    (Γ ⊢[PRAAx] rateReading d L r (rates a D d.columns) s P τ h k g w D (precision z s r D) goal) := by
  intro z b source fund pay
  let u := localProducer s P τ h k r (fixed d L r) g w
  let v := rates a D d.columns
  exact read (z.height s b D) r (v.numerator d.columns r) (v.denominator d.columns r) goal p
    (u.guards r s b D hm hp hd) source (payments z s a r D goal p hm hp fund pay)
    (at_columns (initial a) D d.columns r hd)

#print axioms sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
