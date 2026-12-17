import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBinaryOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceField
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceReduction

/-! # The binary residue and the four odd conductor tests -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open Primes (prime)
open PairedDiscriminants (TraceProgram)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder
open private p2 p3 p5 p7 p11 from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

theorem quadratic_unit (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] (quadratic : TraceOrder n).unitBound p :=
  unit_standard hp quadratic_valid.andE₁ rfl

theorem tail11_unit (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] (tail11 : TraceOrder n).unitBound p :=
  unit_extend hp (cyclotomic_num 10 (by decide) (le_refl one)) quadratic_valid rfl (quadratic_unit hp)

theorem tail7_unit (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] (tail7 : TraceOrder n).unitBound p :=
  unit_extend hp (cyclotomic_num 6 (by decide) (le_refl one)) tail11_valid rfl (tail11_unit hp)

theorem tail5_unit (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] (tail5 : TraceOrder n).unitBound p :=
  unit_extend hp (cyclotomic_num 4 (by decide) (le_refl one)) tail7_valid rfl (tail7_unit hp)

theorem tail3_unit (b : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] (tail3 b).unitBound p :=
  unit_extend hp (ternary_valid b) tail5_valid rfl (tail5_unit hp)

theorem binary_residue (a b : PTm n) :
    Γ ⊢[PRAAx] (binary a).residues (tail3 b) (num 2) :=
  binary_residues p2 (tail3_valid b) (tail3_unit b p2) (reduced_2 b) (binary_cycles a p2)

def oddCycles (b : PTm n) :=
  (cyclotomic (num 11) (num 10) one).cycleTests (num 11) one ⋏
  (cyclotomic (num 7) (num 6) one).cycleTests (num 7) one ⋏
  (cyclotomic (num 5) (num 4) one).cycleTests (num 5) one ⋏
  (cyclotomic (num 3) (num 2) (pw (num 3) b)).cycleTests (num 3) (pw (num 3) b)

theorem residues_of_cycles (a b : PTm n) (tests : Γ ⊢[PRAAx] oddCycles b) :
    Γ ⊢[PRAAx] residueTests a b := by
  unfold oddCycles at tests
  ipra_rcases tests as ⟨c11,c7,c5,c3⟩
  unfold residueTests
  refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_)))
  · exact cyclotomic_residues p11 (num_le (a := 2) (b := 10) (by decide)) (.eqRefl _)
      (le_refl one) quadratic_valid (quadratic_unit p11) reduced_11 c11
  · exact cyclotomic_residues p7 (num_le (a := 2) (b := 6) (by decide)) (.eqRefl _)
      (le_refl one) tail11_valid (tail11_unit p7) reduced_7 c7
  · exact cyclotomic_residues p5 (num_le (a := 2) (b := 4) (by decide)) (.eqRefl _)
      (le_refl one) tail7_valid (tail7_unit p5) reduced_5 c5
  · exact cyclotomic_residues p3 (le_refl two) (.eqRefl _)
      (pw_one_le (num_le (a := 1) (b := 3) (by decide)) b) tail5_valid (tail5_unit p3) reduced_3 c3
  · exact binary_residue a b

theorem field_of_cycles (a b : PTm n) (tests : Γ ⊢[PRAAx] oddCycles b) :
    Γ ⊢[PRAAx] (tables a b).field :=
  field_of_residues a b (residues_of_cycles a b tests)

theorem data_of_cycles (a b : PTm n) (prog : TraceProgram n) (tests : Γ ⊢[PRAAx] oddCycles b) :
    Γ ⊢[PRAAx] data a b prog :=
  data_of_residues a b prog (residues_of_cycles a b tests)

#print axioms tail3_unit
#print axioms binary_residue
#print axioms residues_of_cycles
#print axioms field_of_cycles
#print axioms data_of_cycles

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
