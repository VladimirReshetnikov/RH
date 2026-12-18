import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCancellation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeClearedFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeJets

/-! # Comparing a main-pair norm with an empty row

The common logarithm cancels between the two archimedean estimates.
Each has room for four units per place. The integer multiplying the
ratio costs X units, and one last unit covers the finite mesh.
The row can vary at each prime, but the scalar clearing it is fixed
for each main pair. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Products (fact)
open RationalLogarithmRate (under under_comparison)
open RationalPrimeValuation (nonzero nonnegativeTail)
open RationalSupMetric (numeratorOf denominatorOf)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Scale atIndex atIndexZ at_index indexed finiteValues clearedValues clearingMesh
  cleared_family)
open TerminalGainArchJetRowFold (subst_jet)
open TerminalGainArchScaledJet (jet)
open TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)} {s : Scale} {M L n : PTm 1}

def normComparison (q A B C D T X f J : PTm 1) (a : ZT 1) :=
  nonzero q ⋏ le (zabs (numeratorOf q)*(B*C)) (denominatorOf q*(pw two X*(A*D))) ⋏
    under A B T (a+ZT.ofNat (num 4*f*T)) ⋏
    under D C T (ZT.ofNat (num 4*f*T)-ZT.ofNat J-a)

theorem norm_family (hw : s.w = column M L) (hf : s.F = fact L)
    (t c d : PTm 2) (q A B C D z j u f b w r X Y V E β : PTm 1) (a : ZT 1)
    (ht : Γ ⊢[PRAAx] le one (s.U*s.F)) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*s.N) L) (hr : Γ ⊢[PRAAx] le (num 5) r)
    (room : Γ ⊢[PRAAx] le ((X+num 8*f+one)*(s.U*s.F)) β)
    (hz : indexed Γ n ⊢[PRAAx] le z (atIndex r))
    (marked : indexed Γ n ⊢[PRAAx] weightFloor c (atIndex u) (var 0) (atIndex b) j (atIndex r))
    (rest : indexed Γ n ⊢[PRAAx] weightFloor d (monus (atIndex f) (atIndex u))
      (var 0) (atIndex w) j (atIndex r))
    (arch : indexed Γ n ⊢[PRAAx] normComparison q A B C D (s.index.U*s.index.F)
      (atIndex X) (atIndex f)
      (atIndex Y*mainJets c d (atIndex u) (atIndex f) (var 0) z
        (atIndex M) (atIndex L) (atIndex E) (atIndex V)) a)
    (cover : indexed Γ n ⊢[PRAAx] nonnegativeTail q s.index.N)
    (tests : indexed Γ n ⊢[PRAAx] clearedValues s.index t q)
    (mesh : indexed Γ n ⊢[PRAAx] clearingMesh s.index t q (atIndex M)) :
    Γ ⊢[PRAAx] (finiteValues t).each s n
      (ZT.ofNat β-ZT.ofNat (Y*(u*jet M L E V b+monus f u*jet M L E V w))) := by
  have ri : indexed Γ n ⊢[PRAAx] le (num 5) (atIndex r) := by
    simpa only [atIndex,scalarAt,subst_le,PTm.subst_num] using at_index n hr
  have ti : indexed Γ n ⊢[PRAAx] le one (s.index.U*s.index.F) := by
    simpa only [Scale.index,atIndex,scalarAt,subst_le,PTm.subst_mul,one,PTm.subst_succ,
      PTm.subst_zero] using at_index n ht
  have slack : indexed Γ n ⊢[PRAAx] le ((atIndex X+num 8*atIndex f+one)*
      (s.index.U*s.index.F)) (atIndex β) := by
    simpa only [Scale.index,atIndex,scalarAt,subst_le,PTm.subst_mul,PTm.subst_add,
      PTm.subst_num,one,PTm.subst_succ,PTm.subst_zero] using at_index n room
  unfold normComparison at arch
  have nz := arch.andE₁
  have cmp := arch.andE₂.andE₁
  have top := arch.andE₂.andE₂.andE₁
  have bottom := arch.andE₂.andE₂.andE₂
  refine cleared_family hw hf ht hm hl (under_comparison ti nz cmp top bottom) cover tests mesh ?_
  have lower := main_jets (atIndex M) (atIndex L) (atIndex E) (atIndex V) ri hz marked rest
  simp only [atIndexZ,ZT.subst_sub,ZT.subst_ofNat,PTm.subst_mul,PTm.subst_add,
    PTm.subst_monus,subst_jet]
  simp only [atIndex,scalarAt] at lower slack ⊢
  ipra_zle sl slack + 𝔞 (Syn.subst (fun _ => sndT (var 0)) Y)*sl lower

#print axioms norm_family

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
