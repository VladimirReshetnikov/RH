import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisSide
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexResponseColumns

/-! # Pass a polynomial estimate to the packet at every embedding

The short auxiliary columns use a separate threshold. Changing
the response budget leaves their tests unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalArgmin (rationalLE subst_rationalLE transitive)
open TerminalGeneratorSide (reference subst_reference)
open TerminalLatticeSource (observed subst_observed)
open TerminalRowGramMixedHadamard (auxiliaryColumns subst_auxiliaryColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E F L P m u b c N k G X r U z R S M : PTm n}

theorem energy_mono (h : Γ ⊢[PRAAx] energyAt E L U m b N G X z R)
    (e : Γ ⊢[PRAAx] rationalLE R S) :
    Γ ⊢[PRAAx] energyAt E L U m b N G X z S := by
  unfold energyAt
  ipra_enter [ht,hx] with [h,e] using [subst_energyAt,subst_responseCost,subst_rationalLE]
  ipra_specialize h at (var 1) as v with [ht] using [energyAt,subst_responseCost,subst_rationalLE,
    LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift']
  ipra_specialize v at (var 0) as w with [hx] using [subst_responseCost,subst_rationalLE]
  exact transitive w e

theorem polynomial_mono (h : Γ ⊢[PRAAx] polynomialTests E L P m c b N G X z R)
    (e : Γ ⊢[PRAAx] rationalLE R S) :
    Γ ⊢[PRAAx] polynomialTests E L P m c b N G X z S := by
  unfold polynomialTests
  ipra_enter [hj] with [h,e] using [subst_polynomialTests,subst_rationalLE,subst_projectorAt,subst_energyAt]
  ipra_specialize h at (var 0) as v with [hj] using [polynomialTests,subst_projectorAt,subst_energyAt]
  exact .andI v.andE₁ (energy_mono v.andE₂ e)

def polynomialPacket (E F L P m u c b N k G X r R M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    let A := pool (Syn.shift F) (Syn.shift m) (Syn.shift L) (Syn.shift u)
    let B := family A (Syn.shift P) (Syn.shift c) (Syn.shift N) (Syn.shift k)
      (Syn.shift G) (Syn.shift X) (Syn.shift r)
    polynomialTests (Syn.shift E) (Syn.shift L) (Syn.shift P) (Syn.shift m)
      (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift G) (Syn.shift X)
      (entry (observed (Syn.shift F) (Syn.shift m) (Syn.shift u)) (var 0)) (Syn.shift R) ⋏
    auxiliaryColumns one (reference (Syn.shift E) B (Syn.shift m) (var 0)
      (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k)
      (Syn.shift G) (Syn.shift X) (Syn.shift r))
      (Syn.shift b*Syn.shift c) (Syn.shift k) (Syn.shift r) zero (Syn.shift M))

ipra_subst polynomialPacket [Syn.shift_subst,Syn.subst_shift,subst_entry,subst_pool,subst_family,
  subst_reference,subst_polynomialTests,subst_observed,subst_auxiliaryColumns]

theorem packet_of_polynomial (h : Γ ⊢[PRAAx] polynomialPacket E F L P m u c b N k G X r R M)
    (e : Γ ⊢[PRAAx] rationalLE R S) :
    Γ ⊢[PRAAx] packetTests E (pool F m L u) P m c b N k G X r S M := by
  unfold packetTests
  ipra_enter [hi] with [h,e] using [subst_polynomialPacket,subst_rationalLE,subst_pool,
    subst_templateEnergy,subst_family,subst_reference,subst_auxiliaryColumns]
  ipra_specialize h at (var 0) as v with [hi] using [polynomialPacket,subst_family,subst_reference,
    subst_polynomialTests,subst_observed,subst_auxiliaryColumns]
  exact .andI (template_of_polynomial hi (polynomial_mono v.andE₁ e)) v.andE₂

#print axioms energy_mono
#print axioms polynomial_mono
#print axioms packet_of_polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
