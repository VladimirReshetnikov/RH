import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaMetric
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaPolynomial
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleSlotSum

/-! The auxiliary columns use only the good projection. Store the
original translated values in the first support row and use a unit
weight there. All further rows have weight zero, so the same outer
projection code works for any positive support width. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaAuxiliary

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr entry_length_one)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalHorner (qmul canonical horner_canonical)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalMonicReduction (singleton singleton_lookup singleton_length)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSingleSlotSum (slot slotBody slot_at slot_hit slot_miss sum_slot)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarColumnSelection (cell_congr)
open RationalArithmetic (select select_one select_zero)
open RationalGaussianEmbedding (embed_congr scalarOne scalarZero embed_one embed_zero)
open TerminalCrossPolynomial (value)
open TerminalCrossStack (rows adjoint at_row at_adjoint)
open TerminalThetaMetric (constant at_constant)
open TerminalThetaPolynomial (response support group inputs translate at_translate at_input at_chain)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bit (x : PTm n) := select (eqb x zero) scalarZero scalarOne
def unitBody : PTm 3 := constant (bit (var 0)) (var 2)
def unit (d X : PTm n) := table unitBody X one d
def listBody : PTm 2 := singleton (entry (var 1) (var 0))
def packet (P C d G X : PTm n) := pairT (sequence listBody G P) (pairT (unit d X) C)

ipra_subst bit
ipra_subst unit
ipra_subst packet

theorem group_at (P C d G X : PTm n) :
    Γ ⊢[PRAAx] group (packet P C d G X) ≐ C :=
  (snd_pair (sequence listBody G P) (pairT (unit d X) C)).sndE

theorem response_at (P C d G X t x i : PTm n) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] cell (response (packet P C d G X) t) x i ≐ cell P t i := by
  have e : Γ ⊢[PRAAx] response (packet P C d G X) t ≐ singleton (entry P t) := by
    refine (entry_congr (fst_pair _ _) (.eqRefl t)).eqTrans ((sequence_decode listBody (x := P) ht).eqTrans ?_)
    ipra_eval [listBody]
  have row := (entry_length_one (Γ := Γ) x (singleton_length (entry P t))).eqTrans (singleton_lookup _)
  exact (cell_congr e (.eqRefl x) (.eqRefl i)).eqTrans (entry_congr row (.eqRefl i))

theorem direct (P C d G X t i : PTm n) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] cell (response (packet P C d G X) t) zero i ≐ cell P t i :=
  response_at P C d G X t zero i ht

theorem support_at (P C d G X x : PTm n) (hx : Γ ⊢[PRAAx] lt x X) :
    Γ ⊢[PRAAx] cell (support (packet P C d G X)) x zero ≐ constant (bit x) d := by
  have e := (snd_pair (Γ := Γ) (sequence listBody G P) (pairT (unit d X) C)).fstE
  refine (cell_congr e (.eqRefl x) (.eqRefl zero)).eqTrans
    ((table_lookup unitBody X one d x zero hx (le_refl one)).eqTrans ?_)
  ipra_eval [unitBody]

theorem weight (P C d G X z x : PTm n) (hx : Γ ⊢[PRAAx] lt x X) :
    Γ ⊢[PRAAx] cell (rows false (support (packet P C d G X)) d X one z) x zero ≐
      RationalGaussianEmbedding.embed (bit x) := by
  exact (at_row false _ _ _ _ _ _ _ hx (le_refl one)).eqTrans
    ((TerminalCrossPolynomial.congr (support_at P C d G X x hx)).eqTrans (at_constant _ _ _))

theorem single (P C d N G X z t i x : PTm n)
    (ht : Γ ⊢[PRAAx] lt t G) (hi : Γ ⊢[PRAAx] lt i N) (hx : Γ ⊢[PRAAx] lt x X) :
    let U := packet P C d G X
    Γ ⊢[PRAAx] qmul (cell (adjoint (response U t) d X N z) i x)
      (cell (rows false (support U) d X one z) x zero) ≐ slot x zero (value (cell P t i) d z) := by
  intro U
  refine (qmul_congr (at_adjoint (response U t) d X N z i x hi hx) (weight P C d G X z x hx)).eqTrans ?_
  ipra_by_cases e : x ≐ zero with *
  · have read := (cell_congr (.eqRefl (response U t)) e (.eqRefl i)).eqTrans (direct P C d G X t i ht)
    have hit := (embed_congr (select_one _ scalarZero scalarOne (eqb_of_eq e))).eqTrans embed_one
    exact (qmul_congr (TerminalCrossPolynomial.congr read) hit).eqTrans
      ((qmul_one_right _ (horner_canonical _ _ _)).eqTrans (slot_hit _ _ _ e).eqSymm)
  · have miss := (embed_congr (select_zero _ scalarZero scalarOne (eqb_of_ne e))).eqTrans embed_zero
    exact (qmul_congr (.eqRefl _) miss).eqTrans
      ((qmul_zero_right _).eqTrans (slot_miss _ _ _ e).eqSymm)

theorem input (P C d N G X z t i : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) (ht : Γ ⊢[PRAAx] lt t G) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (inputs (packet P C d G X) d N G X z) i t ≐ value (cell P t i) d z := by
  let U := packet P C d G X
  refine (at_input U d N G X z i t hi ht).eqTrans
    ((TerminalCrossPolynomial.congr (at_chain U d N G X t i ht hi)).eqTrans
      ((at_translate U d N X z t i hi).eqTrans ?_))
  refine (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqTrans
    (Prf.eqTrans ?_ (sum_slot zero X _ (horner_canonical _ _ _) hX))
  unfold scalarDot GaussianRationalSingleSlotSum.slotSum
  apply GaussianRationalFiniteSum.sum_congr_bounded
  dsimp only [U]
  ipra_enter [hx] with [hi,ht]
  ipra_scope x sh Δ shifting [P,C,d,N,G,X,z,t,i]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((single P' C' d' N' G' X' z' t' i' x ht hi hx).eqTrans (slot_at _ _ _).eqSymm)

#print axioms response_at
#print axioms support_at
#print axioms input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaAuxiliary
