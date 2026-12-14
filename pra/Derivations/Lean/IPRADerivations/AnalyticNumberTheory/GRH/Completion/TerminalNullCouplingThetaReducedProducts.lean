import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectRow

/-! # Testing the products in the reduced source packet

Given the projected coefficient table A, the left side of every
address comparison can be computed using A and the projected form.
The auxiliary field product on the right still precedes projection.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projectedTable (f : PTm 2) (p I d x A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
    scalarVector (Syn.shift p) (Syn.shift I) one (inst2 f (var 0) (Syn.shift x)) ≐
      entry (Syn.shift A) (var 0))
ipra_subst projectedTable [Syn.subst_shift,Syn.shift_subst,subst_scalarVector,subst_inst2,subst_entry]

def reducedProducts (p I F r t d L Z B A E : PTm n) :=
  let N := wordLength (Syn.shift d) (Syn.shift L)
  let j := quo (var 0) (FiniteSeries.wordBlock (Syn.shift d) (Syn.shift L))
  let W := projectJet (Syn.shift p) (Syn.shift I) N (Syn.shift Z)
  Fm.all (lt (var 0) N ⟶
    monicMul (Syn.shift p) (Syn.shift I) zero zero (entry (Syn.shift A) j)
      (entry (jetPower (Syn.shift p) (Syn.shift I) zero zero N W j) (var 0)) ≐
    scalarVector (Syn.shift p) (Syn.shift I) one
      (coeffMul (Syn.shift p) (Syn.shift F) (Syn.shift r) (Syn.shift t)
        (entry (Syn.shift E) j) (entry (jetPower (Syn.shift p) (Syn.shift F)
          (Syn.shift r) (Syn.shift t) N (Syn.shift B) j) (var 0))))
ipra_subst reducedProducts [Syn.subst_shift,Syn.shift_subst,subst_wordLength,FiniteSeries.subst_wordBlock,
  subst_projectJet,subst_monicMul,subst_scalarVector,subst_coeffMul,subst_entry,subst_jetPower,quo]

theorem projected_product_at (f : PTm 2) (p I q D R S U V d L Z x A i : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (table : Γ ⊢[PRAAx] projectedTable f p I d x A)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let N := wordLength d L
    let j := quo i (FiniteSeries.wordBlock d L)
    Γ ⊢[PRAAx] scalarVector p I one (monicMul q D R S (inst2 f j x) (entry (jetPower q D R S N Z j) i)) ≐
      monicMul p I zero zero (entry A j) (entry (jetPower p I zero zero N (projectJet p I N Z) j) i) := by
  intro N j
  have hj := Division.quo_lt_of_lt_mul (word_block_pos d L) hi
  ipra_specialize table at j as coeff with [hj] using [projectedTable,subst_scalarVector,subst_inst2,subst_entry]
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  have map := jet_map_power projectBody q D R S p I zero zero (pairT p I) N Z j hom
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,bound,_,hR,low,_,_⟩
  refine (project_monic_mul p q D I R S zero _ _ hp hq div lo bound hR low).eqTrans ?_
  exact mul_pair_congr _ _ _ _ coeff
    ((project_jet_at _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr map (.eqRefl i)))

theorem products_of_entries (f : PTm 2) (p I q D R S U V F r t d L Z B x A E : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (table : Γ ⊢[PRAAx] projectedTable f p I d x A)
    (eq : Γ ⊢[PRAAx] projectedEntries f p I q D R S F r t d L Z B x E) :
    Γ ⊢[PRAAx] reducedProducts p I F r t d L Z B A E := by
  unfold projectedEntries at eq
  unfold reducedProducts
  ipra_enter [hi] with [packet,table] using [subst_parameterPacket,subst_projectedTable,subst_wordLength,
    FiniteSeries.subst_wordBlock,subst_projectJet,subst_monicMul,subst_scalarVector,subst_coeffMul,
    subst_entry,subst_jetPower,quo]
  ipra_scope i sh Δ shifting [Z]
  exact (projected_product_at f _ _ _ _ _ _ _ _ _ _ Z' _ _ i packet table hi).eqSymm.eqTrans
    (eq.allOpen.wk.impE hi)

theorem entries_of_products (f : PTm 2) (p I q D R S U V F r t d L Z B x A E : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (table : Γ ⊢[PRAAx] projectedTable f p I d x A)
    (eq : Γ ⊢[PRAAx] reducedProducts p I F r t d L Z B A E) :
    Γ ⊢[PRAAx] projectedEntries f p I q D R S F r t d L Z B x E := by
  unfold reducedProducts at eq
  unfold projectedEntries
  ipra_enter [hi] with [packet,table] using [subst_parameterPacket,subst_projectedTable,subst_wordLength,
    FiniteSeries.subst_wordBlock,subst_scalarVector,subst_coeffMul,subst_inst2,subst_entry,subst_jetPower,quo]
  ipra_scope i sh Δ shifting [Z]
  exact (projected_product_at f _ _ _ _ _ _ _ _ _ _ Z' _ _ i packet table hi).eqTrans (eq.allOpen.wk.impE hi)

#print axioms subst_projectedTable
#print axioms subst_reducedProducts
#print axioms projected_product_at
#print axioms products_of_entries
#print axioms entries_of_products

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
