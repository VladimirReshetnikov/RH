import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedEntry

/-! # Projected entries are independent of the chosen slope solution

Only the product in the original algebra is rewritten. The auxiliary
field product stays intact even if the retained coordinates form a
proper prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem project_product_congr (q p D I R S U V A B Z : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (eq : Γ ⊢[PRAAx] scalarVector p I one A ≐ scalarVector p I one B) :
    Γ ⊢[PRAAx] scalarVector p I one (monicMul q D R S A Z) ≐
      scalarVector p I one (monicMul q D R S B Z) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,dim,hR,low,root,inv⟩
  refine (project_monic_mul p q D I R S zero A Z hp hq div lo hi hR low).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ eq (.eqRefl _)).eqTrans
    (project_monic_mul p q D I R S zero B Z hp hq div lo hi hR low).eqSymm

def sameSlopePrefix (f g : PTm 2) (p I N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
      scalarVector (Syn.shift p) (Syn.shift I) one (inst2 f (var 0) (Syn.shift x)) ≐
      scalarVector (Syn.shift p) (Syn.shift I) one (inst2 g (var 0) (Syn.shift y)))
ipra_subst sameSlopePrefix [subst_scalarVector,subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem change_entries (f g : PTm 2) (p q d D I R S U V x y F r t L Z B E : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (agree : Γ ⊢[PRAAx] sameSlopePrefix f g p I (succ d) x y)
    (match₀ : Γ ⊢[PRAAx] projectedEntries f p I q D R S F r t d L Z B x E) :
    Γ ⊢[PRAAx] projectedEntries g p I q D R S F r t d L Z B y E := by
  unfold projectedEntries at match₀ ⊢
  ipra_enter [hi] with [packet,agree] using [subst_parameterPacket,subst_sameSlopePrefix,subst_wordLength,FiniteSeries.subst_wordBlock,
    subst_scalarVector,subst_coeffMul,subst_inst2,subst_entry,subst_jetPower,quo]
  ipra_scope i sh Δ shifting [q,d,D,R,S,L,Z]
  let j := quo i (FiniteSeries.wordBlock d' L')
  have hj := Division.quo_lt_of_lt_mul (word_block_pos d' L') hi
  ipra_specialize agree at j as eq with [hj] using [sameSlopePrefix,subst_scalarVector,subst_inst2]
  let w := entry (jetPower q' D' R' S' (wordLength d' L') Z' j) i
  exact (project_product_congr _ _ _ _ _ _ _ _ _ _ w packet eq.eqSymm).eqTrans (match₀.allOpen.wk.impE hi)

theorem transport_projected_entries (f g : PTm 2) (p d D I R S U V a h m x y F r t L Z B E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (low : Γ ⊢[PRAAx] correctionOrder f (pw p (d+d)) D x)
    (low' : Γ ⊢[PRAAx] correctionOrder g (pw p (d+d)) D y)
    (rows : Γ ⊢[PRAAx] slopeRows f p (d+d) D R S (MonicBasis.basis (pw p (d+d)) D one) d a h m x)
    (rows' : Γ ⊢[PRAAx] slopeRows g p (d+d) D R S (MonicBasis.basis (pw p (d+d)) D one) d a h m y)
    (match₀ : Γ ⊢[PRAAx] projectedEntries f p I (pw p (d+d)) D R S F r t d L Z B x E) :
    Γ ⊢[PRAAx] projectedEntries g p I (pw p (d+d)) D R S F r t d L Z B y E := by
  refine change_entries f g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ packet ?_ match₀
  unfold sameSlopePrefix
  ipra_enter [hi] with [hp,wide,packet,low,low',rows,rows'] using [subst_prime,subst_parameterPacket,
    subst_correctionOrder,subst_slopeRows,MonicBasis.subst_basis,subst_scalarVector,subst_inst2,pw]
  exact slope_projection f g _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp wide packet low low' rows rows' hi

#print axioms transport_projected_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
