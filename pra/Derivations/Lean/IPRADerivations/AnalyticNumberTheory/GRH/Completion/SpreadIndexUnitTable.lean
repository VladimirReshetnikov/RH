import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisAuxiliary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitFilling

/-! The complete sequence of transformations for the coordinate
table, including the initial dictionary and the basis attachment. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationPrefix (short long)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta)
open RationalArithmetic (select_one select_zero)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open TableAddress (addresses)
open TerminalGeneratorCoordinate (projected)
open TerminalGeneratorReference (subst_reference)
open TerminalGeneratorSide (reference_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W T D X v r p j : PTm n}

def unitTable (W T D X v r o : PTm n) :=
  let P := reflectedPackets T D (unitPackets X v) (X+v) v one one X r
  let A := packetsAt W P (X+v) one v one X r o
  TerminalGeneratorSide.reference (identityMat one) A one zero (X+v) one one v one X r

ipra_subst unitTable [subst_reflectedPackets,subst_unitPackets,subst_packetsAt,
  TerminalGeneratorSide.subst_reference,subst_identityMat]

theorem unit_first (W T D o : PTm n) (hp : Γ ⊢[PRAAx] lt p (X+v))
    (hr : Γ ⊢[PRAAx] le r v) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (unitTable W T D X v r o) p j ≐
      projected (unitAttached W (redirect T D) X p (addresses o X r) j) one zero zero one X := by
  let P := reflectedPackets T D (unitPackets X v) (X+v) v one one X r
  have h0 := lt_of_le_of_lt (zero_le _) hj
  have hv := lt_of_lt_of_le h0 hr
  have e : Γ ⊢[PRAAx] cell P p zero ≐ selected (redirect T D) (unitTemplate X p) one one X := by
    refine (reflected_at _ _ _ _ _ _ _ hp hv).eqTrans ((select_one _ _ _ (short _ _ h0)).eqTrans ?_)
    unfold mirror
    ipra_rw [first_packet hp hv] using [subst_selected]
  refine (reference_one (packetsAt W P (X+v) one v one X r o) one zero one X r hp
    (lt_of_lt_of_le hj hr)).eqTrans ?_
  ipra_rw [packet_attachment W P one one X o hp hr hj,e] using [subst_reference,subst_attached]
  exact select_one _ _ _ (short _ _ hj)

theorem unit_tail (o : PTm n) (h : Γ ⊢[PRAAx] unitLookup W (redirect T D))
    (hp : Γ ⊢[PRAAx] lt p (X+v)) (hj : Γ ⊢[PRAAx] lt j v)
    (hr : Γ ⊢[PRAAx] le one r) (he : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (unitTable W T D X v r o) p j ≐ delta p (X+j) := by
  let P := reflectedPackets T D (unitPackets X v) (X+v) v one one X r
  have e : Γ ⊢[PRAAx] cell P p j ≐ direct (redirect T D) (unitExtra X p j) one one := by
    refine (reflected_at _ _ _ _ _ _ _ hp hj).eqTrans ((select_zero _ _ _ (long _ _ he)).eqTrans ?_)
    ipra_rw [extra_packet hp hj (le_trans hr he)] using [subst_direct]
  refine (reference_one (packetsAt W P (X+v) one v one X r o) one zero one X r hp hj).eqTrans ?_
  have d := column_at (Γ := Γ) W P (X+v) one v one X r p j hp hj
  unfold column at d
  have a := (basis_tail_packets W P one one X o hp hj he).eqTrans
    (d.eqTrans (select_zero _ _ _ (long _ _ he)))
  ipra_rw [a,e] using [subst_reference,subst_direct]
  exact (select_zero _ _ _ (long _ _ he)).eqTrans (unit_extra_value X p j h)

#print axioms unit_first
#print axioms unit_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
