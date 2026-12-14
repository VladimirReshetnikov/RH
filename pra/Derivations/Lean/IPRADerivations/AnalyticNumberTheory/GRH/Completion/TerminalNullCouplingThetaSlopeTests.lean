import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeDivisibility
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeInitial

/-! # The bounded test through degree d

The two initial slots are automatic from the velocity at zero.
Every remaining slot uses the two scalar divisibility conditions. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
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

def slopeChecks (q p D R S d m y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶ le two (var 0) ⟶
    slopeDivisible (Syn.shift q) (Syn.shift p) (Syn.shift D) (Syn.shift p+one) (var 0)
      (slopeTarget (Syn.shift q) (Syn.shift p) (Syn.shift D) (Syn.shift R) (Syn.shift S)
        (Syn.shift m) (Syn.shift y) (var 0)))
ipra_subst slopeChecks [subst_slopeDivisible,subst_slopeTarget,Syn.subst_shift,Syn.shift_subst]

def slopeTests (p d D R S a h m : PTm n) :=
  slopeChecks (pw p (d+d)) p D R S d m (slopeData p (d+d) D R S d a h)
ipra_subst slopeTests [subst_slopeChecks,subst_slopeData,pw]

theorem slope_tests_of_rows (f : PTm 2) (p d D I R S U V a h m x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (rows : Γ ⊢[PRAAx] slopeRows f p (d+d) D R S (MonicBasis.basis (pw p (d+d)) D one) d a h m x) :
    Γ ⊢[PRAAx] slopeTests p d D R S a h m := by
  have pkt := packet_width _ _ _ _ _ _ _ _ _ packet (le_add_left _ _) wide
  unfold slopeTests slopeChecks
  unfold slopeRows slopeRowTest at rows
  ipra_enter [hi,hj] with [hp,pkt] using [subst_prime,subst_parameterPacket,subst_slopeDivisible,
    subst_slopeTarget,subst_slopeData,pw]
  ipra_scope j sh Δ shifting [x]
  have row := rows.allOpen.wk2.impE hi
  simp only [Syn.shift,subst_monicPower,MonicBasis.subst_basis,subst_slopeData,subst_pairT,pw,
    subst_ap2,PTm.subst_add,PTm.subst_succ,one,PTm.subst_zero] at row
  exact slope_necessary _ _ _ _ _ _ _ _ _ (inst2 f j x') _ hp hj pkt row

theorem slope_target_zero (p d D R S a h m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p (d+d)))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (hj : Γ ⊢[PRAAx] lt j two) :
    let q := pw p (d+d)
    Γ ⊢[PRAAx] slopeTarget q p D R S m (slopeData p (d+d) D R S d a h) j ≐ digitRows q D zero := by
  have z := slope_initial p (d+d) D R S d a h j hp hq hD hR hj
  refine (scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ z (.eqRefl _))).eqTrans ?_
  exact (scalar_right_congr _ _ _ (empty_left_product _ _ _ _ _)).eqTrans (scalar_zero_vec _ _ _)

theorem slope_target_reduced (q p D R S m y j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarVector q D one (slopeTarget q p D R S m y j) ≐ slopeTarget q p D R S m y j := by
  unfold slopeTarget
  ipra_rw [scalar_vector_multiply _ _ _ _ _ hq,one_mul] using [subst_scalarVector]

#print axioms slope_tests_of_rows
#print axioms slope_target_zero
#print axioms slope_target_reduced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
