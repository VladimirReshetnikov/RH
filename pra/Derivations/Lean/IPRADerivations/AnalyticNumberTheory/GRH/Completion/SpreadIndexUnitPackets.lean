import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitDictionary

/-! One class per output row. The template at column zero reads
a selected coordinate, and each later direct packet points to the
unit in the fresh row X+j. The filling and group have size one. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalMonicReduction (singleton singleton_lookup subst_singleton)
open GaussianScalarColumnSelection (cell_congr)
open RationalArithmetic (select select_zero select_one)
open TerminalThetaPolynomial (response group)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p j x v X : PTm n}

private def coordBody : PTm 3 := eqb (var 2) (var 0)

def unitTemplate (X p : PTm n) :=
  pairT (singleton (table coordBody X one p)) (pairT zero (singleton (singleton one)))

def unitExtra (X p j : PTm n) :=
  pairT (singleton (singleton (eqb p (X+j)))) (singleton (singleton one))

private def unitPacketBody : PTm 3 :=
  select (Signum.sg (var 1)) (unitTemplate (var 2) (var 0)) (unitExtra (var 2) (var 0) (var 1))

def unitPackets (X v : PTm n) := table unitPacketBody (X+v) v X

ipra_subst unitTemplate [subst_singleton,subst_table]
ipra_subst unitExtra [subst_singleton]
ipra_subst unitPackets [subst_table]

theorem unit_response (p : PTm n) (hx : Γ ⊢[PRAAx] lt x X) :
    Γ ⊢[PRAAx] cell (response (unitTemplate X p) zero) x zero ≐ eqb p x := by
  have e : Γ ⊢[PRAAx] response (unitTemplate X p) zero ≐ table coordBody X one p :=
    (entry_congr (fst_pair _ _) (.eqRefl _)).eqTrans (singleton_lookup _)
  refine (cell_congr e (.eqRefl _) (.eqRefl _)).eqTrans
    ((table_lookup coordBody _ _ _ _ _ hx (le_refl one)).eqTrans ?_)
  ipra_eval [coordBody]

theorem unit_group (X p : PTm n) :
    Γ ⊢[PRAAx] cell (group (unitTemplate X p)) zero zero ≐ one := by
  refine (cell_congr (snd_pair _ _).sndE (.eqRefl _) (.eqRefl _)).eqTrans ?_
  exact (entry_congr (singleton_lookup _) (.eqRefl _)).eqTrans (singleton_lookup _)

theorem unit_extra (X p j : PTm n) :
    Γ ⊢[PRAAx] cell (fstT (unitExtra X p j)) zero zero ≐ eqb p (X+j) ⋏
      cell (sndT (unitExtra X p j)) zero zero ≐ one := by
  refine .andI ((cell_congr (fst_pair _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_)
    ((cell_congr (snd_pair _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_)
  all_goals exact (entry_congr (singleton_lookup _) (.eqRefl _)).eqTrans (singleton_lookup _)

private theorem packet_read (hp : Γ ⊢[PRAAx] lt p (X+v)) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] cell (unitPackets X v) p j ≐
      select (Signum.sg j) (unitTemplate X p) (unitExtra X p j) := by
  refine (table_lookup unitPacketBody _ _ _ _ _ hp hj).eqTrans ?_
  ipra_eval [unitPacketBody,subst_unitTemplate,subst_unitExtra]

theorem first_packet (hp : Γ ⊢[PRAAx] lt p (X+v)) (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] cell (unitPackets X v) p zero ≐ unitTemplate X p :=
  (packet_read hp (show Γ ⊢[PRAAx] lt zero v from hv)).eqTrans (select_zero _ _ _ Signum.sg_zero)

theorem extra_packet (hp : Γ ⊢[PRAAx] lt p (X+v)) (hj : Γ ⊢[PRAAx] lt j v)
    (hj' : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] cell (unitPackets X v) p j ≐ unitExtra X p j :=
  (packet_read hp hj).eqTrans (select_one _ _ _ (Common.sg_of_one_le hj'))

#print axioms unit_response
#print axioms unit_group
#print axioms unit_extra
#print axioms first_packet
#print axioms extra_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
