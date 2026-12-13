import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentVectors
import IPRADerivations.Foundations.ConstantRadixPacking

/-! Pack the spaced site addresses into the unique coordinate word
selected by the monomial. Entrywise fit suffices even if the sum is large. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bounded (F Q x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶
    lt (inst2 addressBody (var 0) (Syn.shift x)) (Syn.shift F))
ipra_subst bounded [Syn.subst_shift,Syn.shift_subst,subst_inst2]

def fits (p F J c P Q : PTm n) := bounded F Q (addressData p J c P)
ipra_subst fits

def position (p F J c P Q : PTm n) := packed addressBody Q (addressData p J c P) F
ipra_subst position

theorem fits_of_total (p F J c P Q : PTm n) (h : Γ ⊢[PRAAx] lt (bandIndex p J c P Q) F) :
    Γ ⊢[PRAAx] fits p F J c P Q := by
  unfold fits bounded
  ipra_enter [hs] with [h] using [subst_bandIndex,subst_addressData]
  exact lt_of_le_of_lt (sum_term_le addressBody hs) h

theorem position_lt (p F J c P Q : PTm n) (h : Γ ⊢[PRAAx] fits p F J c P Q) :
    Γ ⊢[PRAAx] lt (position p F J c P Q) (pw F Q) := packed_lt _ _ _ _ h

theorem position_digit (p F J c P Q s : PTm n)
    (h : Γ ⊢[PRAAx] fits p F J c P Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] digit F (position p F J c P Q) s ≐ inst2 addressBody s (addressData p J c P) :=
  packed_digit _ _ _ _ _ h hs

theorem position_entry (p F J c P Q w s : PTm n)
    (h : Γ ⊢[PRAAx] fits p F J c P Q) (hF : Γ ⊢[PRAAx] le one F) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] inst2 wordWeightBody s (pairT F (pairT (vectors p F J c P Q) w)) ≐
      eqb (digit F w s) (digit F (position p F J c P Q) s) :=
  (word_weight_at _ _ _ _).eqTrans ((entry_congr (vector_at _ _ _ _ _ _ _ hs) (.eqRefl _)).eqTrans
    ((coordinate_vector_at _ _ _ (tuple_digit_bound F w s hF)).eqTrans
      (Common.congrEqb (.eqRefl _) (position_digit p F J c P Q s h hs).eqSymm)))

#print axioms fits_of_total
#print axioms position_lt
#print axioms position_digit
#print axioms position_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
