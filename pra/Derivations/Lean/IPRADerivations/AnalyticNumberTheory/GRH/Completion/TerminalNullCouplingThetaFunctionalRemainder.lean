import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalQuadratic

/-! # One row of the functional equation

Only degrees starting at the first positive representative require
input. This includes degree two exactly in the ramified case. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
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
open ModularArithmetic (halfUnit subst_halfUnit odd_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem functional_remainder (s : CurveBranch) (p d D I R S U V P y C X j H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (guard : Γ ⊢[PRAAx] s.guard p) (z : Γ ⊢[PRAAx] s.parameterZero p I P)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (lo : Γ ⊢[PRAAx] le two j)
    (read : Γ ⊢[PRAAx] scalarVector p I one H ≐ entry (s.rawSeries p I d C X) j)
    (eq : Γ ⊢[PRAAx] functionalRow s (pw p (d+d)) p D R S P y j H) :
    Γ ⊢[PRAAx] slopeRemainder s (pw p (d+d)) p D I R S V d y C X j := by
  cases s with
  | inert =>
    ipra_cases (lt_or_le p j) as [high,small] with [hp,wide,packet,z,hj,lo,read,eq]
    · exact functional_high .inert p d D I R S U V P y C X j H hp wide packet z hj
        (lt_of_le_of_lt hp.andE₁ high) read (eq.impE high)
    · exact functional_inert_low _ _ _ _ _ _ _ _ _ _ _ _ hp wide packet hj lo small
  | ramified =>
    ipra_cases (lt_or_eq_of_le lo) as [high,second] with [hp,wide,packet,guard,z,hj,lo,read,eq]
    · exact functional_high .ramified p d D I R S U V P y C X j H hp wide packet z hj high read
        (eq.impE lo)
    · ipra_rw [second.eqSymm] at read using [subst_entry]
      ipra_rw [second.eqSymm] at eq using [subst_functionalRow]
      ipra_rw [second.eqSymm] using [subst_slopeRemainder]
      exact functional_quadratic p d D I R S U V P y C X H hp wide packet guard
        (lt_congr second.eqSymm (.eqRefl _) hj) read eq

def functionalRows (s : CurveBranch) (q p D R S P y d H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
    functionalRow s (Syn.shift q) (Syn.shift p) (Syn.shift D) (Syn.shift R) (Syn.shift S)
      (Syn.shift P) (Syn.shift y) (var 0) (entry (Syn.shift H) (var 0)))
ipra_subst functionalRows [subst_functionalRow,subst_entry,Syn.subst_shift,Syn.shift_subst]

def slopeRemainders (s : CurveBranch) (q p D I R S V d y C X : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶ le two (var 0) ⟶
    slopeRemainder s (Syn.shift q) (Syn.shift p) (Syn.shift D) (Syn.shift I) (Syn.shift R)
      (Syn.shift S) (Syn.shift V) (Syn.shift d) (Syn.shift y) (Syn.shift C) (Syn.shift X) (var 0))
ipra_subst slopeRemainders [subst_slopeRemainder,Syn.subst_shift,Syn.shift_subst]

theorem functional_remainders (s : CurveBranch) (p d D I R S U V P y C X H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (guard : Γ ⊢[PRAAx] s.guard p) (z : Γ ⊢[PRAAx] s.parameterZero p I P)
    (read : Γ ⊢[PRAAx] projectJet p I (succ d) H ≐ s.rawSeries p I d C X)
    (eq : Γ ⊢[PRAAx] functionalRows s (pw p (d+d)) p D R S P y d H) :
    Γ ⊢[PRAAx] slopeRemainders s (pw p (d+d)) p D I R S V d y C X := by
  unfold slopeRemainders
  ipra_enter [hj,lo] with [hp,wide,packet,guard,z,read,eq] using [subst_prime,subst_parameterPacket,
    CurveBranch.subst_guard,CurveBranch.subst_parameterZero,subst_projectJet,CurveBranch.subst_rawSeries,
    subst_functionalRows,subst_slopeRemainder,pw]
  ipra_scope j sh Δ shifting [p,I,d,H]
  ipra_specialize eq at j as row with [hj] using [functionalRows,subst_functionalRow,subst_entry]
  exact functional_remainder s _ _ _ _ _ _ _ _ _ _ _ _ _ (entry H' j) hp wide packet guard z hj lo
    ((project_jet_at p' I' (succ d') H' j hj).eqSymm.eqTrans (entry_congr read (.eqRefl j))) row

#print axioms functional_remainder
#print axioms functional_remainders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
