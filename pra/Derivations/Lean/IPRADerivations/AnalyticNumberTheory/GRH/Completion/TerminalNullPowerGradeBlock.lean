import IPRADerivations.Combinatorics.Multinomial.WeightedDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBasic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetUsage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffLast
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripCoupling

/-! The last direction of a coupling contributes exactly its own charge. An absent direction contributes zero at the same grade. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Combinatorics.Multinomial (lower_charge)
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open ReplayLinear (gradesAt couplingAt coupling_grade)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem graded_zero (p W D I G : PTm n) (hI : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] gradedEquations p W D I G zero := by
  refine .andI (graded_shift _ _ _ _ hI) ?_
  unfold gradedScalar
  ipra_rw [quo_zero,mul_zero]

variable (a : FamilyNetwork n)

def edgeBlock (H b e s r d j v l : PTm n) :=
  let N := slotCount a.Q b
  monus one (eqb (entry (degreeCounts (succ d) j N) v) zero) *
    couplingAt a H b e s r (degreeCounts (succ d) (monus j (pw (succ d) v)) N) v l

theorem edge_block_grade (H b D I e s r d j v l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited) (he : Γ ⊢[PRAAx] lt e a.r)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) (slotCount a.Q b)))
    (hv : Γ ⊢[PRAAx] lt v (slotCount a.Q b)) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j (slotCount a.Q b)) (slotCount a.Q b) ≐
      succ (pw a.p (entry a.edges e))) :
    let N := slotCount a.Q b
    Γ ⊢[PRAAx] gradedEquations a.p (pw a.p a.J) D I
      (TerminalJetChain.charge (gradesAt a b I) (degreeCounts (succ d) j N) N)
      (edgeBlock a H b e s r d j v l) := by
  intro N
  dsimp only [edgeBlock]
  have hbase := Common.one_le_succ (Γ := Γ) d
  ipra_cases (zero_or_succ (entry (degreeCounts (succ d) j N) v)) as [z,succ]
    with [hbase,hp,hI,hb,perm,lim,he,hs,hr,hj,hv,hl,degree]
  · ipra_rw [Common.eqb_compl_zero_of_eq z,zero_mul] using [subst_gradedEquations]
    exact graded_zero _ _ _ _ _ hI
  have pos := Common.one_le_of_pos succ
  have deg := lower_degree _ _ _ _ _ hbase hj hv pos degree
  have cost := lower_charge (gradesAt a b I) _ _ _ _ hbase hj hv pos
  ipra_rw [Common.eqb_compl_one_of_ne (OrderTactics.ne_zero_of_one_le pos),one_mul,cost.eqSymm]
    using [subst_gradedEquations]
  exact coupling_grade a H b D I e s r _ v l hp hI hb perm lim he hs hr hv hl deg

#print axioms graded_zero
#print axioms edge_block_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
