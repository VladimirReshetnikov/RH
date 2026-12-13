import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffCollected
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffMissing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerGradeBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffTotal

/-! Match the sparse block of the actual transpose with the weighted coupling at full precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open ReplayLinear (sum_grade_prf transfer_grade gradedSummands)
open Primes (prime)
open Fermat (subst_prime)
open ReplayLinear (gradesAt transposeInput extend tariffsAt)
open GradeBudget (partner)
open MinorSubst (volume subst_volume)
open LiftDual (flipMatrix subst_flipMatrix)
open GaussianRationalFiberVandermonde (subst_table)
open SiteRead (unitInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def substitutedBlock (H b e s r d j v l : PTm n) :=
  let M := transposeInput a H (tariffsAt a b) b
  columnBlock a.p a.degree a.S H M d (slotCount a.Q b) b a.m s (partner a e s) r
    (pw a.p (entry a.edges e)) j l v

theorem substituted_block_at (H b e s r d j v l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p)
    (room : Γ ⊢[PRAAx] lt (pw a.p (entry a.edges e)) d)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) (slotCount a.Q b)))
    (hv : Γ ⊢[PRAAx] lt v (slotCount a.Q b)) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j (slotCount a.Q b)) (slotCount a.Q b) ≐
      succ (pw a.p (entry a.edges e))) :
    Γ ⊢[PRAAx] rem (substitutedBlock a H b e s r d j v l) (pw a.p (succ H)) ≐
      edgeBlock a H b e s r d j v l := by
  let M := transposeInput a H (tariffsAt a b) b
  let N := slotCount a.Q b
  let k := pw a.p (entry a.edges e)
  have hF := le_trans (Common.one_le_succ _) hl
  dsimp only [edgeBlock]
  ipra_cases (zero_or_succ (entry (degreeCounts (succ d) j N) v)) as [z,nonzero]
    with [hp,hF,room,hj,hv,hl,degree]
  · have none := missing_partner a.p a.degree a.S H M d N b a.m s (partner a e s) r k j l v room hv z
    exact ((congrAp2 remF none (.eqRefl _)).eqTrans (rem_zero _)).eqTrans
      (mul_eq_zero_of_left (Common.eqb_compl_zero_of_eq z)).eqSymm
  have pos := Common.one_le_of_pos nonzero
  ipra_rw [Common.eqb_compl_one_of_ne (OrderTactics.ne_zero_of_one_le pos),one_mul]
  exact collected_partner a.p a.degree a.S H M d a.Q b a.m s (partner a e s) r k j l v
    hp hF room hj degree hv hl pos

theorem block_grade_raw (H b D I e s r d j v l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited) (he : Γ ⊢[PRAAx] lt e a.r)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hr : Γ ⊢[PRAAx] lt r b)
    (room : Γ ⊢[PRAAx] lt (pw a.p (entry a.edges e)) d)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) (slotCount a.Q b)))
    (hv : Γ ⊢[PRAAx] lt v (slotCount a.Q b)) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j (slotCount a.Q b)) (slotCount a.Q b) ≐
      succ (pw a.p (entry a.edges e))) :
    let N := slotCount a.Q b
    Γ ⊢[PRAAx] gradedEquations a.p (pw a.p a.J) D I
      (TerminalJetChain.charge (gradesAt a b I) (degreeCounts (succ d) j N) N)
      (substitutedBlock a H b e s r d j v l) := by
  intro N
  refine grade_unreduced a.p H _ _ _ _ _ hp hI ?_
  ipra_rw [substituted_block_at a H b e s r d j v l hp room hj hv hl degree]
    using [subst_gradedEquations]
  exact edge_block_grade a H b D I e s r d j v l hp hI hb perm lim he hs hr hj hv hl degree

#print axioms substituted_block_at
#print axioms block_grade_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
