import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFit

/-! Compare the polynomial blocks to a full reference frame
using only the two filled tables at one generator label. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalCrossStack (stack)
open TerminalGeneratorFilling (rect filling)
open TerminalGeneratorProjection (query controls)
open TerminalGeneratorReference (comparison sources)
open TerminalGeneratorSide (reference runError runBound)
open TerminalThetaRows (polynomials width)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem at_source (left : Bool) (A F P m i c b N k G X r z H Q D R B K J Y : PTm n)
    (q : Γ ⊢[PRAAx] query A m H Q D i z R)
    (hb : Γ ⊢[PRAAx] le one b) (hx : Γ ⊢[PRAAx] le one X)
    (hr : Γ ⊢[PRAAx] le r k) (hf : Γ ⊢[PRAAx] filling F b N K)
    (s : Γ ⊢[PRAAx] sources A P m D B c N k G X r)
    (p : Γ ⊢[PRAAx] fits left (reference F P m i c b N k G X r) Y (b*c) k J R) :
    Γ ⊢[PRAAx] rect (stack left (polynomials F (TerminalTraceFamily.family A m P c N k G X r)
      (pred m) c b N k G X) (width (pred m)) (b*c) k z) Y (b*c) k
      (runError m H Q B G X N K + J) (J + runBound B G X N K) R := by
  have t := (controls q).andE₂
  have v := comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hx hr s
  exact fit_block left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb t
    (TerminalGeneratorFilling.rows _ _ _ _ _ _ _ _ _ _ _ hb t hf v) p

variable (a : Data n) (r : PTm n)

def inputsAt (P D B : PTm n) :=
  sources a.generator P a.degree D B a.classes a.coordinates a.columns a.group a.support r

def tableAt (P i : PTm n) :=
  reference a.filling P a.degree i a.classes a.rows a.coordinates a.columns a.group a.support r

def pairFits (i Y J R : PTm n) :=
  fits true (tableAt a r a.conjugate i) Y (a.rows*a.classes) a.columns J R ⋏
  fits false (tableAt a r a.original i) Y (a.rows*a.classes) a.columns J R

def entryLoss (H Q B K J : PTm n) :=
  runError a.degree H Q B a.group a.support a.coordinates K + J

def entryCap (B K J : PTm n) := J + runBound B a.group a.support a.coordinates K

theorem at_label (i Y z H Q D R B K J : PTm n)
    (q : Γ ⊢[PRAAx] query a.generator a.degree H Q D i z R)
    (hb : Γ ⊢[PRAAx] le one a.rows) (hx : Γ ⊢[PRAAx] le one a.support)
    (hr : Γ ⊢[PRAAx] le r a.columns) (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (s : Γ ⊢[PRAAx] inputsAt a r a.conjugate D B) (t : Γ ⊢[PRAAx] inputsAt a r a.original D B)
    (p : Γ ⊢[PRAAx] pairFits a r i Y J R) :
    Γ ⊢[PRAAx] aligned (a.field r) Y (entryLoss a H Q B K J) (entryCap a B K J) R z :=
  .andI (at_source true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hb hx hr hf s p.andE₁)
    (at_source false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hb hx hr hf t p.andE₂)

#print axioms at_source
#print axioms at_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
