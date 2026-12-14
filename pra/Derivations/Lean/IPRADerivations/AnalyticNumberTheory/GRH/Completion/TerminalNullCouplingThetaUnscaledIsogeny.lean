import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyProjection
import IPRADerivations.Algebra.FiniteSeries.OffsetRescaleLeading
import IPRADerivations.Algebra.FiniteSeries.ShiftRescaleInitial

/-! # From the unscaled endomorphism to the finite parameter recursion

The input has a linear term P, a unit b in degree m, and a remainder
of order at least I+m. The root relation uses the inverse J of b.
Shifted rescaling computes the nonlinear series and its reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def endomorphismTail (q D N m b W : PTm n) := jetAdd q D N (jetMonomial q D N m b) W

def endomorphismSeries (q D N P m b W : PTm n) :=
  jetAdd q D N (endomorphismTail q D N m b W) (jetMonomial q D N one P)

def unscaledIsogeny (q p D I R S d P J T m b W : PTm n) :=
  let N := succ d
  le two m ⋏ monicMul q D R S (unit (monicPacket q D R S)) P ≐ P ⋏
    monicMul q D R S J b ≐ unit (monicPacket q D R S) ⋏
    sumVector q D (monicMul q D R S P J) (generatorPower q D R S (monus m one)) ≐ digitRows q D zero ⋏
    jetVanish q D N W (I+m) ⋏ jetVanish q D N T one ⋏
    entry T one ≐ scalarVector q D p (unit (monicPacket q D R S)) ⋏
    jetRescale q D R S N P T ≐ evalJet q D R S d N T (endomorphismSeries q D N P m b W)

def scaledEndomorphism (q D R S N J m b W : PTm n) :=
  rescaledTail q D R S N (MonicBasis.basis q D one) J m (endomorphismTail q D N m b W)

theorem unscaled_isogeny (q p D I R S U V d P J T m b W : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (data : Γ ⊢[PRAAx] unscaledIsogeny q p D I R S d P J T m b W) :
    let N := succ d
    let A := shiftRescale q D R S N (MonicBasis.basis q D one) T
    let E := scaledEndomorphism q D R S N J m b W
    Γ ⊢[PRAAx] isogenyEquation q p D R S d P A E ⋏
      projectJet p I N E ≐ jetMonomial p I N m (unit (monicPacket p I zero zero)) := by
  intro N A E
  let X := MonicBasis.basis q D one
  let H := endomorphismTail q D N m b W
  let g := endomorphismSeries q D N P m b W
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,dim,hR,low,root,inv⟩
  have hD := le_trans Common.one_le_two dim
  unfold unscaledIsogeny at data
  ipra_rcases data as ⟨hm,fixed,unitB,assoc,gap,start,tan,eq⟩
  have order : Γ ⊢[PRAAx] jetVanish q D N H m :=
    jet_vanish_add _ _ _ _ _ _ (jet_monomial_vanish _ _ _ _ _)
      (jet_vanish_weaken _ _ _ _ _ _ gap (le_add_left _ _))
  have split := rescaled_tail_split q D R S N X P J m H g hq hD hR
    (le_trans Common.one_le_two hm) order assoc fixed (.eqRefl _)
  have rel := shift_rescale_split q D R S d X P T g E hq hD hR start eq split
  refine .andI (.andI (offset_rescale_normal _ _ _ _ _ _ _ _ hq hD hR)
    (.andI (offset_rescale_vanish _ _ _ _ _ _ _ _ _ start)
    (.andI (offset_rescale_initial _ _ _ _ _ _ _ _ _ hq hD hR (Common.succ_le_succ hd) tan)
    (.andI (jet_vanish_weaken _ _ _ _ _ _ (rescaled_tail_vanish _ _ _ _ _ _ _ _ _ order) hm) rel)))) ?_
  have expansion := rescaled_tail_expansion q D R S N X J m I b W hq hD hR unitB gap
  refine (project_kernel_jet _ _ _ _ _ _ _ _ _ _ _ hp hq div lo hi dim hR low root expansion).eqTrans ?_
  exact (jet_map_monomial _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_monomial_congr _ _ _ (.eqRefl _) hom.andE₂.andE₁)

#print axioms unscaled_isogeny

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
