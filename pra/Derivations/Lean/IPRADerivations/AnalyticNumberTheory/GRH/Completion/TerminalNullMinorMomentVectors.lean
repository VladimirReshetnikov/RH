import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentSpacing

/-! Use coordinate vectors indexed by the original band addresses.
A site exponent beyond the width gives an all-zero row. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vectorBody : PTm 2 :=
  coordinateVector (fstT (var 1)) (inst2 addressBody (var 0) (sndT (var 1)))

def vectors (p F J c P Q : PTm n) :=
  sequence vectorBody Q (pairT F (addressData p J c P))
ipra_subst vectors

theorem vector_at (p F J c P Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (vectors p F J c P Q) s ≐
      coordinateVector F (inst2 addressBody s (addressData p J c P)) := by
  refine (sequence_decode vectorBody hs).eqTrans ?_
  unfold inst2
  simp only [vectorBody,subst_coordinateVector,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  change Γ ⊢[PRAAx] coordinateVector (fstT (pairT F (addressData p J c P)))
    (inst2 addressBody s (sndT (pairT F (addressData p J c P)))) ≐
    coordinateVector F (inst2 addressBody s (addressData p J c P))
  have a := fst_pair (Γ := Γ) F (addressData p J c P)
  have v := congrInst2 addressBody (Prf.eqRefl (Γ := Γ) s) (snd_pair F (addressData p J c P))
  ipra_congr (coordinateVector (var 0) (var 1) : PTm 2) with [a,v] using [subst_coordinateVector]

theorem word_at (p F J c Q b e w s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] inst2 wordWeightBody s (pairT F (pairT (vectors p F J c (degreeCounts b e Q) Q) w)) ≐
      eqb (digit F w s) (siteWeight p J c s * digit b e s) := by
  refine (word_weight_at _ _ _ _).eqTrans ?_
  refine (entry_congr (vector_at _ _ _ _ _ _ _ hs) (.eqRefl _)).eqTrans ?_
  refine (coordinate_vector_at _ _ _ (tuple_digit_bound F w s hF)).eqTrans ?_
  have a := (address_body (Γ := Γ) p J c (degreeCounts b e Q) s).eqTrans
    (congrMul (.eqRefl _) (degree_counts_at _ _ _ _ hs))
  ipra_rw [a]

#print axioms vector_at
#print axioms word_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
