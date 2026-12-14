import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeTests

/-! # Recover all slope rows at double precision

The initial values are fixed by the curve. In each higher degree,
apply the two gcd checks to the known target and use the explicit
quotient in the original packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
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

private theorem recover_slope_at (p d D R S U V a h m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (p+one) R S U V)
    (tests : Γ ⊢[PRAAx] slopeTests p d D R S a h m)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    let q := pw p (d+d)
    let y := slopeData p (d+d) D R S d a h
    let c := inst2 derivativeWeight j p
    let C := generatorPower q D R S (p+one)
    let x := slopeCode q p D R S V m y
    Γ ⊢[PRAAx] scalarVector q D c (monicMul q D R S C (inst2 slopeProgram j x)) ≐
      slopeTarget q p D R S m y j := by
  intro q y c C x
  have hq := packet.andE₂.andE₁
  have low := slope_program_order (Γ := Γ) q p D R S V m y
  ipra_cases (lt_or_le j two) as [early,late] with [hp,packet,tests,hj,hq,low]
  · have tail := packet.andE₂.andE₂.andE₂.andE₂.andE₂
    ipra_specialize low at j as z with [early] using [correctionOrder,subst_inst2,subst_coeffZero]
    have base := slope_target_zero p d D R S a h m j hp hq (le_trans Common.one_le_two tail.andE₁)
      tail.andE₂.andE₁ early
    refine (scalar_right_congr q D c ((mul_pair_congr q D R S (.eqRefl C) z).eqTrans
      (empty_product q D R S C))).eqTrans ?_
    exact (scalar_zero_vec _ _ _).eqTrans base.eqSymm
  · ipra_specialize tests at j as div with [hj,late] using [slopeTests,slopeChecks,
      subst_slopeDivisible,subst_slopeTarget]
    have read := slope_program_high q p D R S V m y j late
    refine (scalar_right_congr q D c (mul_pair_congr q D R S (.eqRefl C) read)).eqTrans ?_
    exact slope_sufficient p d j D (p+one) R S U V _ hp late (Common.le_of_lt_succ hj) packet
      (slope_target_reduced q p D R S m y j (le_trans Common.one_le_two hq)) div

theorem slope_rows_of_tests (p d D I R S U V a h m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (tests : Γ ⊢[PRAAx] slopeTests p d D R S a h m) :
    Γ ⊢[PRAAx] slopeRows slopeProgram p (d+d) D R S (MonicBasis.basis (pw p (d+d)) D one) d a h m
      (slopeCode (pw p (d+d)) p D R S V m (slopeData p (d+d) D R S d a h)) := by
  have pkt := packet_width _ _ _ _ _ _ _ _ _ packet (le_add_left _ _) wide
  unfold slopeRows slopeRowTest
  ipra_enter [hj] with [hp,pkt,tests] using [subst_prime,subst_parameterPacket,subst_slopeTests,
    subst_coeffScale,subst_coeffMul,subst_coeffPower,subst_inst2,subst_monicPower,
    MonicBasis.subst_basis,subst_slopeCode,subst_slopeData,pw]
  ipra_scope j sh Δ shifting [p,d,D,R,S,U,V,a,h,m]
  exact recover_slope_at p' d' D' R' S' U' V' a' h' m' j hp pkt tests hj

#print axioms slope_rows_of_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
